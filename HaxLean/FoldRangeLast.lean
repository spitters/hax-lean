/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import HaxLean.FoldRange

/-!
# The last iteration of `Hax.foldRange`

`Hax.foldRange 0 (k + 1)` applies the step at index `k` to `Hax.foldRange 0 k`. The lemmas
`unseal` `Hax.foldRange` locally, so downstream proofs need not.

## Main results

* `Hax.foldRange_go_succ_last` — the last-step equation for the worker `Hax.foldRange.go`.
* `Hax.foldRange_succ_last` — the last-step equation for `Hax.foldRange 0 (k + 1)`.
-/

@[expose] public section
set_option autoImplicit false

namespace Hax

unseal Hax.foldRange in
/-- `foldRange.go` over `n + 1` indices applies the step at the last index to the fold over
    the first `n`. -/
theorem foldRange_go_succ_last {α : Type} (f : Int → α → α) :
    ∀ (n : Nat) (s : Int) (a : α),
      Hax.foldRange.go f (n + 1) s a = f (s + n) (Hax.foldRange.go f n s a) := by
  intro n
  induction n with
  | zero => intro s a; simp [Hax.foldRange.go]
  | succ n ih =>
    intro s a
    have h := ih (s + 1) (f s a)
    grind [Hax.foldRange.go]

unseal Hax.foldRange in
/-- `foldRange 0 (k + 1)` applies the step at `k` to `foldRange 0 k`. -/
theorem foldRange_succ_last {α : Type} (k : Nat) (init : α) (f : Int → α → α) :
    Hax.foldRange 0 ((k : Int) + 1) init f = f k (Hax.foldRange 0 k init f) := by
  have h1 : (((k : Int) + 1) - 0).toNat = k + 1 := by omega
  have h2 : ((k : Int) - 0).toNat = k := by omega
  have h3 := foldRange_go_succ_last f k 0 init
  simp only [Hax.foldRange, h1, h2, h3, Int.zero_add]

end Hax
