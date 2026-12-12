module
@[expose] public section
namespace Lz4Cli

-- What an LZ4 frame means, as `doc/lz4_Frame_format.md` and `doc/lz4_Block_format.md` of lz4 v1.10.0
-- define it: the bytes a decoder gives back for it.

abbrev Byte := Fin 256

-- Four bytes as a little-endian word.
def word (b0 b1 b2 b3 : Byte) : BitVec 32 :=
  BitVec.ofNat 32 (b0.val + 256 * b1.val + 65536 * b2.val + 16777216 * b3.val)

-- XXH32 with seed 0, as `xxhash.h` defines it.
def prime1 : BitVec 32 := 0x9E3779B1
def prime2 : BitVec 32 := 0x85EBCA77
def prime3 : BitVec 32 := 0xC2B2AE3D
def prime4 : BitVec 32 := 0x27D4EB2F
def prime5 : BitVec 32 := 0x165667B1

def round (accumulator lane : BitVec 32) : BitVec 32 :=
  (accumulator + lane * prime2).rotateLeft 13 * prime1

-- Each whole 16-byte stripe goes to the four accumulators, a word to each; then the bytes left.
def stripes : List Byte → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 →
    (BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32) × List Byte
  | a0 :: a1 :: a2 :: a3 :: b0 :: b1 :: b2 :: b3 :: c0 :: c1 :: c2 :: c3 :: d0 :: d1 :: d2 :: d3 :: rest,
    v1, v2, v3, v4 =>
    stripes rest (round v1 (word a0 a1 a2 a3)) (round v2 (word b0 b1 b2 b3)) (round v3 (word c0 c1 c2 c3))
      (round v4 (word d0 d1 d2 d3))
  | rest, v1, v2, v3, v4 => ((v1, v2, v3, v4), rest)

-- The bytes past the stripes: a word at a time while four are left, then a byte at a time.
def tail : List Byte → BitVec 32 → BitVec 32
  | b0 :: b1 :: b2 :: b3 :: rest, hash => tail rest ((hash + word b0 b1 b2 b3 * prime3).rotateLeft 17 * prime4)
  | byte :: rest, hash => tail rest ((hash + BitVec.ofNat 32 byte.val * prime5).rotateLeft 11 * prime1)
  | [], hash => hash

def avalanche (hash : BitVec 32) : BitVec 32 :=
  let hash := (hash ^^^ (hash >>> 15)) * prime2
  let hash := (hash ^^^ (hash >>> 13)) * prime3
  hash ^^^ (hash >>> 16)

def xxh32 (input : List Byte) : BitVec 32 :=
  let length := BitVec.ofNat 32 input.length
  if 16 ≤ input.length then
    let ((v1, v2, v3, v4), rest) := stripes input (prime1 + prime2) prime2 0 (0 - prime1)
    avalanche (tail rest (v1.rotateLeft 1 + v2.rotateLeft 7 + v3.rotateLeft 12 + v4.rotateLeft 18 + length))
  else avalanche (tail input (prime5 + length))

-- A length of 15 in a token goes on in the bytes after it: each adds itself, and one below 255 is
-- the last.
def extend (length : Nat) : List Byte → Option (Nat × List Byte)
  | byte :: rest => if byte.val = 255 then extend (length + 255) rest else some (length + byte.val, rest)
  | [] => none

def lengthFrom (nibble : Nat) (rest : List Byte) : Option (Nat × List Byte) :=
  if nibble = 15 then extend 15 rest else some (nibble, rest)

-- `count` bytes, each copied from `offset` bytes before it: a match may overlap what it writes.
def copy (output : Array Byte) (offset : Nat) : Nat → Array Byte
  | 0 => output
  | count + 1 => copy (output.push (output[output.size - offset]?.getD 0)) offset count

-- The sequences of a compressed block, decoded after `output`: literals, then a match from at most as
-- far back as the block has decoded. The last sequence is literals alone and ends the block. When the
-- block has a match, its last five bytes are literals and its last match starts twelve or more bytes
-- before its end. `fuel` only bounds the recursion: each sequence takes at least its token.
def sequences : (fuel : Nat) → List Byte → Array Byte → (lastMatch : Option Nat) → Option (Array Byte)
  | 0, _, _, _ => none
  | _ + 1, [], _, _ => none
  | fuel + 1, token :: rest, output, lastMatch => do
    let (literals, rest) ← lengthFrom (token.val / 16) rest
    let taken := rest.take literals
    guard (taken.length = literals)
    let output := output ++ taken.toArray
    match rest.drop literals with
    | [] =>
      match lastMatch with
      | none => some output
      | some start => if 5 ≤ literals ∧ start + 12 ≤ output.size then some output else none
    | low :: high :: rest =>
      let offset := low.val + 256 * high.val
      guard (0 < offset ∧ offset ≤ output.size)
      let (matched, rest) ← lengthFrom (token.val % 16) rest
      sequences fuel rest (copy output offset (matched + 4)) (some output.size)
    | [_] => none

def decodeBlock (data : List Byte) : Option (Array Byte) :=
  sequences (data.length + 1) data #[] none

-- The block maximum size a descriptor byte names: 64 KiB, 256 KiB, 1 MiB or 4 MiB.
def blockMaximum (descriptor : Byte) : Option Nat :=
  if descriptor.val = 0x40 then some 65536
  else if descriptor.val = 0x50 then some 262144
  else if descriptor.val = 0x60 then some 1048576
  else if descriptor.val = 0x70 then some 4194304
  else none

-- The blocks up to the end mark, each decoded on its own and appended to `content`; then the bytes
-- after the end mark. A size with its high bit set holds its data as it is. Neither a block's data nor
-- what it decodes to is larger than the maximum. `fuel` only bounds the recursion.
def blocks (maximum : Nat) : (fuel : Nat) → List Byte → Array Byte → Option (Array Byte × List Byte)
  | 0, _, _ => none
  | fuel + 1, b0 :: b1 :: b2 :: b3 :: rest, content =>
    let size := (word b0 b1 b2 b3).toNat
    if size = 0 then some (content, rest) else do
      let length := size % 2^31
      let data := rest.take length
      guard (length ≤ maximum ∧ data.length = length)
      let decoded ← if size < 2^31 then decodeBlock data else some data.toArray
      guard (decoded.size ≤ maximum)
      blocks maximum fuel (rest.drop length) (content ++ decoded)
  | _ + 1, _, _ => none

-- The content of `frame` when it is exactly one LZ4 frame of the kind `lz4` writes by default:
-- independent blocks of any maximum size and a content checksum, with no block checksums, content
-- size or dictionary. Anything else, including bytes past the frame's end, is `none`.
def decodeFrame : List Byte → Option (List Byte)
  | m0 :: m1 :: m2 :: m3 :: flags :: descriptor :: check :: rest => do
    guard (word m0 m1 m2 m3 = 0x184D2204)
    guard (flags.val = 0x64)
    let maximum ← blockMaximum descriptor
    guard (check.val = ((xxh32 [flags, descriptor]) >>> 8).toNat % 256)
    let (content, rest) ← blocks maximum (rest.length + 1) rest #[]
    match rest with
    | [c0, c1, c2, c3] => if word c0 c1 c2 c3 = xxh32 content.toList then some content.toList else none
    | _ => none
  | _ => none

end Lz4Cli
