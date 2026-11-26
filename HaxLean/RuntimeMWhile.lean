/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/

module

public import HaxLean.RuntimeM

/-!
# Loop rules for the `while` loops of `RustM`

`Hax.whileFoldM` and `Hax.whileFoldReturnM` are defined by `partial_fixpoint`: a run that does
not stop is `div`, which satisfies no postcondition of the total-correctness interpretation
`HaxLean.Aeneas.Std.RustM.instStdWP`. Their loop rules therefore take, besides an invariant
`inv` on the loop state, a `Nat` measure that each trip continuing the loop decreases, as in
the vendored Aeneas rule `HaxLean.Aeneas.Std.loop.spec_decr_nat`.

The monadic condition `cond s` is specified against a logical condition `c s`: from `inv s`
it returns a Boolean equal to `decide (c s)` and keeps `inv s`. A trip of the body starts in
`inv s ∧ c s`; a loop that leaves through its condition ends in `inv s ∧ ¬ c s`.

## Main results

* `Hax.whileFoldM_spec`: loop rule of `Hax.whileFoldM`; a `Break v` of the body establishes
  `brk v`, and the loop exits through its condition in `inv s ∧ ¬ c s`.
* `Hax.whileFoldReturnM_spec`: loop rule of `Hax.whileFoldReturnM`; a loop break `brk`, a
  function return `ret`, and the exit through the condition in `inv s ∧ ¬ c s`.

Both rules carry `@[spec]`; a proof passes the rule with its invariant, measure and condition
to `vcgen` or `rust_vc`, as the example at the end of the module does.
-/

@[expose] public section

set_option autoImplicit false

namespace Hax

open HaxLean.Aeneas.Std (RustM Error)
open _root_.Std.WP Lean.Order

/-- Loop rule of `whileFoldM`: an invariant `inv`, kept by the condition `cond`, which decides
`c`, and by each trip of the body `f` that continues, while that trip decreases `measure`. -/
@[spec]
theorem whileFoldM_spec {α β : Type} (init : α) (cond : α → RustM Bool)
    (f : α → RustM (ControlFlow β α)) {epost : Error → Prop} (measure : α → Nat)
    (inv : α → Prop) (c : α → Prop) (brk : β → Prop)
    (hcond : ∀ s, Triple (cond s) (inv s) (fun b => inv s ∧ (b = true ↔ c s)) epost)
    (hstep : ∀ s, Triple (f s) (inv s ∧ c s)
      (fun r => match r with
        | .Break v => brk v
        | .Continue s' => inv s' ∧ measure s' < measure s) epost) :
    Triple (whileFoldM init cond f) (inv init)
      (fun r => match r with
        | .Break v => brk v
        | .Continue s => inv s ∧ ¬ c s) epost := by
  have key : ∀ n s, measure s < n → Triple (whileFoldM s cond f) (inv s)
      (fun r => match r with
        | .Break v => brk v
        | .Continue s => inv s ∧ ¬ c s) epost := by
    intro n
    induction n with
    | zero => intro s hs; omega
    | succ n ih =>
      intro s hs
      rw [whileFoldM]
      refine Triple.bind _ _ _ (hcond s) (fun b => ?_)
      cases b with
      | false =>
        exact Triple.pure _ (fun h => ⟨h.1, fun hc => Bool.false_ne_true (h.2.mpr hc)⟩)
      | true =>
        have h1 : Triple (f s) (inv s ∧ (true = true ↔ c s))
            (fun r => match r with
              | .Break v => brk v
              | .Continue s' => inv s' ∧ measure s' < measure s) epost :=
          ⟨fun h => (hstep s).le_wp ⟨h.1, h.2.mp rfl⟩⟩
        refine Triple.bind _ _ _ h1 (fun r => ?_)
        cases r with
        | Break v => exact Triple.pure _ (fun h => h)
        | Continue s' => exact ⟨fun h => (ih s' (by omega)).le_wp h.1⟩
  exact key (measure init + 1) init (Nat.lt_succ_self _)

/-- Loop rule of `whileFoldReturnM`: as `whileFoldM_spec`, where a trip of the body may also
break out of the loop (`Break (Continue v)`, establishing `brk v`) or return from the
function (`Break (Break v)`, establishing `ret v`). -/
@[spec]
theorem whileFoldReturnM_spec {α β γ : Type} (init : α) (cond : α → RustM Bool)
    (f : α → RustM (ControlFlow (ControlFlow β γ) α)) {epost : Error → Prop}
    (measure : α → Nat) (inv : α → Prop) (c : α → Prop) (ret : β → Prop) (brk : γ → Prop)
    (hcond : ∀ s, Triple (cond s) (inv s) (fun b => inv s ∧ (b = true ↔ c s)) epost)
    (hstep : ∀ s, Triple (f s) (inv s ∧ c s)
      (fun r => match r with
        | .Break (.Break v) => ret v
        | .Break (.Continue v) => brk v
        | .Continue s' => inv s' ∧ measure s' < measure s) epost) :
    Triple (whileFoldReturnM init cond f) (inv init)
      (fun r => match r with
        | .Break v => ret v
        | .Continue (.Break v) => brk v
        | .Continue (.Continue s) => inv s ∧ ¬ c s) epost := by
  have key : ∀ n s, measure s < n → Triple (whileFoldReturnM s cond f) (inv s)
      (fun r => match r with
        | .Break v => ret v
        | .Continue (.Break v) => brk v
        | .Continue (.Continue s) => inv s ∧ ¬ c s) epost := by
    intro n
    induction n with
    | zero => intro s hs; omega
    | succ n ih =>
      intro s hs
      rw [whileFoldReturnM]
      refine Triple.bind _ _ _ (hcond s) (fun b => ?_)
      cases b with
      | false =>
        exact Triple.pure _ (fun h => ⟨h.1, fun hc => Bool.false_ne_true (h.2.mpr hc)⟩)
      | true =>
        have h1 : Triple (f s) (inv s ∧ (true = true ↔ c s))
            (fun r => match r with
              | .Break (.Break v) => ret v
              | .Break (.Continue v) => brk v
              | .Continue s' => inv s' ∧ measure s' < measure s) epost :=
          ⟨fun h => (hstep s).le_wp ⟨h.1, h.2.mp rfl⟩⟩
        refine Triple.bind _ _ _ h1 (fun r => ?_)
        cases r with
        | Break r =>
          cases r with
          | Break v => exact Triple.pure _ (fun h => h)
          | Continue v => exact Triple.pure _ (fun h => h)
        | Continue s' => exact ⟨fun h => (ih s' (by omega)).le_wp h.1⟩
  exact key (measure init + 1) init (Nat.lt_succ_self _)

end Hax

namespace Hax.RuntimeMWhileExamples

open HaxLean.Aeneas.Std (RustM Error)
open _root_.Std.WP Lean.Order

/-- A counting loop `while i < n { i += 1 }` with a checked increment stops at `n`; the loop
rule is given the invariant `i ≤ n`, the measure `n - i` and the condition `i < n`. -/
example (n : Int) (hn : 0 ≤ n ∧ n < 2 ^ 32) :
    ⦃True⦄
      whileFoldM (β := Empty) (0 : Int) (fun i => pure (decide (i < n)))
        (fun i => do let j ← addM_w 32 i 1; pure (.Continue j))
    ⦃fun r => match r with
      | .Break _ => False
      | .Continue i => i = n⦄ := by
  rust_vc [whileFoldM_spec (0 : Int) (fun i => pure (decide (i < n)))
    (fun i => do let j ← addM_w 32 i 1; pure (.Continue j))
    (fun i => (n - i).toNat) (fun i => 0 ≤ i ∧ i ≤ n) (fun i => i < n) (fun _ => False)]

end Hax.RuntimeMWhileExamples
