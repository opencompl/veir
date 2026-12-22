import ExArray

def main : IO Unit := do
  let a := ExArray.empty.extend 12
  let b := a.blit32 4 0x0C
  unless a.read64 0 == 0 && b.read64 0 == 0x0000000C00000000 do
    throw (IO.userError "copy/read/write check failed")
  let c := b.blit64 0 123456789
  unless c.read64 0 == 123456789 do
    throw (IO.userError "64-bit check failed")
  let d := ExArray.empty.push 42 (by decide)
  unless d.uget 0 (by simp only [d, ExArray.push_size]; decide) == 42 && d.usize == 1 do
    throw (IO.userError "push check failed")
  -- Values wider than 8 bytes, and 8-byte values that do not fit a boxed `Nat`, take the
  -- arbitrary-precision path of `buffed_ex_array_read` and `buffed_ex_array_blit`.
  let big : Nat := 0x0123456789ABCDEFFEDCBA9876543210
  let e := (ExArray.empty.extend 20).blitNat 2 16 big
  unless e.readNat 2 16 == big && e.readNat 2 8 == big % 2 ^ 64
      && e.readNat 10 8 == big / 2 ^ 64 && e.read64 2 == 0xFEDCBA9876543210 do
    throw (IO.userError "wide read/write check failed")
  let f := (ExArray.empty.extend 12).blitNat 0 12 big
  unless f.readNat 0 12 == big % 2 ^ 96 do
    throw (IO.userError "partial-chunk read/write check failed")
  IO.println "ExArray tests passed"
