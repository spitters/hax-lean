/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Std.Tactic.BVDecide
public meta import Std.Tactic.BVDecide.Reflect

/-!
# Word-bound side goals and the tactics that close them

Side goals of the kind a step of a monadic extraction leaves in crypto code: a bound on
a word computed from bounded words, stated over `Nat` and over `BitVec 64` with the bounds
as hypotheses. The operations are the products of bounded limbs, shifts, masks, the
conditional add `d + ((0 - (d >>> 63)) &&& C)`, a Barrett remainder, a Montgomery step and a
high multiply.

Each goal is closed by the first of `omega` and `bv_decide` that closes it. The `Nat` goals
that `omega` does not close (a product of two variables, a mask, the Barrett remainder with
its large constants, a high multiply) are stated over `BitVec 64`, where `bv_decide` closes
each; the high multiply goes through the 128-bit zero extension of its operands.
-/

set_option autoImplicit false

namespace HaxLean.Range.RangeTacTest

/-! ## Goals over `Nat` closed by `omega` -/

example (x : Nat) (hx : x < 2 ^ 52) : x >>> 26 < 2 ^ 26 := by omega

example (x : Nat) : x % 2 ^ 26 < 2 ^ 26 := by omega

example (a m : Nat) (ha : a < 3329 * 2 ^ 32) (hm : m < 2 ^ 32) :
    (a + m * 3329) >>> 32 < 2 * 3329 := by omega

/-! ## Goals over `BitVec 64` closed by `bv_decide` -/

example (a b : BitVec 64) (ha : a < 0x4000000#64) (hb : b < 0x4000000#64) :
    a * b < 0x10000000000000#64 := by bv_decide

example (a b c d : BitVec 64) (ha : a < 0x4000000#64) (hb : b < 0x4000000#64)
    (hc : c < 0x4000000#64) (hd : d < 0x4000000#64) :
    a * b + c * d < 0x20000000000000#64 := by bv_decide

example (x : BitVec 64) (hx : x < 0x10000000000000#64) : x >>> 26 < 0x4000000#64 := by
  bv_decide

example (x : BitVec 64) : x &&& 0x3ffffff#64 < 0x4000000#64 := by bv_decide

example (d : BitVec 64) (h : d < 3329#64 ∨ 0 - 3329#64 ≤ d) :
    d + ((0 - (d >>> 63)) &&& 3329#64) < 3329#64 := by bv_decide

example (a : BitVec 64) (ha : a < 65536#64) :
    a - ((a * 20159#64) >>> 26) * 3329#64 < 6658#64 := by bv_decide

example (a m : BitVec 64) (ha : a < 0xd0100000000#64) (hm : m < 0x100000000#64) :
    (a + m * 3329#64) >>> 32 < 6658#64 := by bv_decide

example (a b : BitVec 64) (ha : a < 0x100000000#64) (hb : b < 0x100000000#64) :
    (a * b) >>> 32 < 0x100000000#64 := by bv_decide

example (a b : BitVec 64) (ha : a < 0x100000000#64) :
    ((a.zeroExtend 128 * b.zeroExtend 128) >>> 64).truncate 64 < 0x100000000#64 := by
  bv_decide

end HaxLean.Range.RangeTacTest
