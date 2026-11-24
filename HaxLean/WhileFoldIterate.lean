/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import HaxLean.Runtime

/-!
# While-folds as iterations of a model step

A `Hax.whileFold` over an encoded state `enc x` whose body, on each encoded state,
continues to the encoding of a model step `step x` or breaks with an encoding `encB x`
of the state, computes the model loop `Hax.iterWhile guard step`: iterate `step` while
`guard` holds. The model loop carries fuel; a measure `μ` that decreases along each step
bounds the trips, so fuel `μ x + 1` suffices.

## Main definitions

* `Hax.iterWhile` — the fuelled model loop: apply `step` while `guard` holds, at most
  as many times as the fuel.

## Main results

* `Hax.whileFold_related_iterate` — a constant-true while-fold whose body is related to
  `guard` and `step` through the encodings breaks with the encoding of the model loop.
* `Hax.whileFold_related_iterate_count` — the counted form: an invariant indexed by the
  number of remaining trips gives `Break` at the `k`-fold iterate of `step`.
* `Hax.whileFold_related_iterate_cond` — a while-fold with a condition and a body that
  only continues returns `Continue` at the encoding of the model loop.
* `Hax.whileFold_break_of_measure` — the Hoare form: an invariant `P` preserved by every
  continuing trip with a decreasing measure, and a postcondition `Q` on each break value,
  give a break value satisfying `Q`.
-/

@[expose] public section

set_option autoImplicit false

namespace Hax

/-- The fuelled model loop: from `x`, apply `step` while `guard` holds, at most `n` times. -/
def iterWhile {σ : Type} (guard : σ → Bool) (step : σ → σ) : Nat → σ → σ
  | 0, x => x
  | n + 1, x => if guard x then iterWhile guard step n (step x) else x

/-- `Nat.repeat` peels its first application at the argument. -/
theorem repeat_succ_apply {σ : Type} (step : σ → σ) (k : Nat) (x : σ) :
    Nat.repeat step (k + 1) x = Nat.repeat step k (step x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact congrArg step (ih x)

section Related

variable {σ α β : Type} (guard : σ → Bool) (step : σ → σ) (enc : σ → α) (encB : σ → β)
  (P : σ → Prop) (μ : σ → Nat) (f : α → ControlFlow β α)

/-- A bounded run of a constant-true while-fold whose body follows `guard` and `step`
through `enc` breaks at the encoding of the model loop when the measure is below the
bound. -/
theorem whileFoldFuel_related_iterate
    (hcont : ∀ x, P x → guard x = true →
      f (enc x) = .Continue (enc (step x)) ∧ P (step x) ∧ μ (step x) < μ x)
    (hbrk : ∀ x, P x → guard x = false → f (enc x) = .Break (encB x)) :
    ∀ (n : Nat) (x : σ), μ x < n → P x →
      whileFoldFuel (fun _ => true) f n (enc x) =
        some (.Break (encB (iterWhile guard step n x))) := by
  intro n
  induction n with
  | zero => intro x h; omega
  | succ n ih =>
    intro x hn hx
    cases hg : guard x with
    | false => simp [whileFoldFuel, iterWhile, hg, hbrk x hx hg]
    | true =>
      obtain ⟨hf, hP, hμ⟩ := hcont x hx hg
      simp only [whileFoldFuel, iterWhile, hg, ite_true, hf]
      exact ih (step x) (by omega) hP

/-- **Loop square for `Hax.whileFold`.** A constant-true while-fold whose body, on the
encoding of an invariant state, continues to the encoding of `step x` with smaller
measure while `guard x` holds, and breaks with `encB x` otherwise, breaks with the
encoding of the model loop `iterWhile guard step` at fuel `μ x + 1`. -/
theorem whileFold_related_iterate
    (hcont : ∀ x, P x → guard x = true →
      f (enc x) = .Continue (enc (step x)) ∧ P (step x) ∧ μ (step x) < μ x)
    (hbrk : ∀ x, P x → guard x = false → f (enc x) = .Break (encB x))
    (x : σ) (hx : P x) :
    whileFold (enc x) (fun _ => true) f = .Break (encB (iterWhile guard step (μ x + 1) x)) :=
  whileFold_eq_of_fuel
    (whileFoldFuel_related_iterate guard step enc encB P μ f hcont hbrk (μ x + 1) x
      (Nat.lt_succ_self _) hx)

end Related

section Count

variable {σ α β : Type} (step : σ → σ) (enc : σ → α) (encB : σ → β)
  (P : Nat → σ → Prop) (f : α → ControlFlow β α)

/-- A bounded run of the counted loop: with `k` trips remaining the run of `k + 1` tests
breaks at the encoding of the `k`-fold iterate of `step`. -/
theorem whileFoldFuel_related_iterate_count
    (hcont : ∀ k x, P (k + 1) x → f (enc x) = .Continue (enc (step x)) ∧ P k (step x))
    (hbrk : ∀ x, P 0 x → f (enc x) = .Break (encB x)) :
    ∀ (k : Nat) (x : σ), P k x →
      whileFoldFuel (fun _ => true) f (k + 1) (enc x) =
        some (.Break (encB (Nat.repeat step k x))) := by
  intro k
  induction k with
  | zero => intro x hx; simp [whileFoldFuel, hbrk x hx, Nat.repeat]
  | succ k ih =>
    intro x hx
    obtain ⟨hf, hP⟩ := hcont k x hx
    rw [whileFoldFuel]
    simp only [ite_true, hf]
    rw [ih (step x) hP, repeat_succ_apply]

/-- **Counted loop square.** A constant-true while-fold with an invariant `P k` indexed by
the number `k` of remaining trips, whose body continues to the encoding of `step x` while
trips remain and breaks with `encB x` when none remain, breaks with the encoding of the
`k`-fold iterate of `step`. -/
theorem whileFold_related_iterate_count
    (hcont : ∀ k x, P (k + 1) x → f (enc x) = .Continue (enc (step x)) ∧ P k (step x))
    (hbrk : ∀ x, P 0 x → f (enc x) = .Break (encB x))
    (k : Nat) (x : σ) (hx : P k x) :
    whileFold (enc x) (fun _ => true) f = .Break (encB (Nat.repeat step k x)) :=
  whileFold_eq_of_fuel (whileFoldFuel_related_iterate_count step enc encB P f hcont hbrk k x hx)

end Count

section Cond

variable {σ α β : Type} (cond : α → Bool) (step : σ → σ) (enc : σ → α)
  (P : σ → Prop) (μ : σ → Nat) (f : α → ControlFlow β α)

/-- A bounded run of a while-fold with condition `cond` whose body follows `step` through
`enc` returns `Continue` at the encoding of the model loop guarded by `cond ∘ enc`. -/
theorem whileFoldFuel_related_iterate_cond
    (hcont : ∀ x, P x → cond (enc x) = true →
      f (enc x) = .Continue (enc (step x)) ∧ P (step x) ∧ μ (step x) < μ x) :
    ∀ (n : Nat) (x : σ), μ x < n → P x →
      whileFoldFuel cond f n (enc x) =
        some (.Continue (enc (iterWhile (fun y => cond (enc y)) step n x))) := by
  intro n
  induction n with
  | zero => intro x h; omega
  | succ n ih =>
    intro x hn hx
    cases hg : cond (enc x) with
    | false => simp [whileFoldFuel, iterWhile, hg]
    | true =>
      obtain ⟨hf, hP, hμ⟩ := hcont x hx hg
      simp only [whileFoldFuel, iterWhile, hg, ite_true, hf]
      exact ih (step x) (by omega) hP

/-- **Loop square with a condition.** A while-fold with condition `cond` whose body, on
the encoding of an invariant state where the condition holds, continues to the encoding
of `step x` with smaller measure, returns `Continue` at the encoding of the model loop
guarded by `cond ∘ enc` at fuel `μ x + 1`. -/
theorem whileFold_related_iterate_cond
    (hcont : ∀ x, P x → cond (enc x) = true →
      f (enc x) = .Continue (enc (step x)) ∧ P (step x) ∧ μ (step x) < μ x)
    (x : σ) (hx : P x) :
    whileFold (enc x) cond f =
      .Continue (enc (iterWhile (fun y => cond (enc y)) step (μ x + 1) x)) :=
  whileFold_eq_of_fuel
    (whileFoldFuel_related_iterate_cond cond step enc P μ f hcont (μ x + 1) x
      (Nat.lt_succ_self _) hx)

end Cond

section Hoare

/-- A bounded run of a while-fold with constant-true condition stops by `Break` within
`μ a + 1` tests when an invariant `P` holds at the start and every trip from a `P`-state
either continues to a `P`-state of smaller measure or breaks to a `Q`-value. -/
theorem whileFoldFuel_break_of_measure {α β : Type} (f : α → ControlFlow β α)
    (P : α → Prop) (Q : β → Prop) (μ : α → Nat)
    (hstep : ∀ a, P a →
      (∃ a', f a = .Continue a' ∧ P a' ∧ μ a' < μ a) ∨ (∃ v, f a = .Break v ∧ Q v)) :
    ∀ (n : Nat) (a : α), μ a < n → P a →
      ∃ v, whileFoldFuel (fun _ => true) f n a = some (.Break v) ∧ Q v := by
  intro n
  induction n with
  | zero => intro a h; omega
  | succ n ih =>
    intro a hn ha
    rcases hstep a ha with ⟨a', hf, ha', hμ⟩ | ⟨v, hf, hv⟩
    · obtain ⟨v, hrun, hv⟩ := ih a' (by omega) ha'
      exact ⟨v, by simp only [whileFoldFuel, ite_true, hf]; exact hrun, hv⟩
    · exact ⟨v, by simp only [whileFoldFuel, ite_true, hf], hv⟩

/-- **The Hoare rule for `Hax.whileFold`.** A while-fold with constant-true condition whose
body, from every state satisfying `P`, either continues to a `P`-state of smaller measure
`μ` or breaks to a value satisfying `Q`, stops by `Break` at a value satisfying `Q`. -/
theorem whileFold_break_of_measure {α β : Type} (f : α → ControlFlow β α)
    (P : α → Prop) (Q : β → Prop) (μ : α → Nat)
    (hstep : ∀ a, P a →
      (∃ a', f a = .Continue a' ∧ P a' ∧ μ a' < μ a) ∨ (∃ v, f a = .Break v ∧ Q v))
    (init : α) (h0 : P init) :
    ∃ v, whileFold init (fun _ => true) f = .Break v ∧ Q v := by
  obtain ⟨v, hrun, hv⟩ :=
    whileFoldFuel_break_of_measure f P Q μ hstep (μ init + 1) init (Nat.lt_succ_self _) h0
  exact ⟨v, whileFold_eq_of_fuel hrun, hv⟩

end Hoare

/-! ## Examples -/

section Examples

/-- The iterate of the counter step `(s, j) ↦ (g j s, j + 1)` from `i` over `m` trips with
`i + m = n` is the range fold of `g` over `[i, n)`. -/
private theorem repeat_counter_eq_foldRange {σ : Type} (n : Int) (g : Int → σ → σ) :
    ∀ (m : Nat) (i : Int) (s : σ), i + m = n →
      Nat.repeat (fun p : σ × Int => (g p.2 p.1, p.2 + 1)) m (s, i) = (foldRange i n s g, n) := by
  intro m
  induction m with
  | zero =>
    intro i s hm
    have hin : i = n := by simpa using hm
    subst hin
    simp [Nat.repeat, foldRange_stop]
  | succ m ih =>
    intro i s hm
    have hlt : i < n := by omega
    rw [repeat_succ_apply, ih (i + 1) (g i s) (by omega), foldRange_step _ _ _ _ hlt]

/-- A counting `Hax.whileFold` whose state `mk s j` carries a counter `j` tested against
`n` is the `Hax.foldRange` of its step, as an instance of the counted loop square. -/
example {S σ : Type} (mk : σ → Int → S) (n : Int)
    (g : Int → σ → σ) (f : S → ControlFlow S S)
    (hf : ∀ s j, f (mk s j) =
      if lt j n then cfContinue (mk (g j s) (add j (1 : Int)))
      else cfBreak (mk s j)) :
    ∀ (m : Nat) (i : Int) (s : σ), i + m = n →
      whileFold (mk s i) (fun _ => true) f = ControlFlow.Break (mk (foldRange i n s g) n) := by
  intro m i s hm
  have h := whileFold_related_iterate_count (fun p : σ × Int => (g p.2 p.1, p.2 + 1))
    (fun p => mk p.1 p.2) (fun p => mk p.1 p.2) (fun k p => p.2 + k = n) f
    (fun k p hp => by
      refine ⟨?_, by dsimp only; omega⟩
      have hlt : p.2 < n := by omega
      simp [hf, lt, hlt, cfContinue, add])
    (fun p hp => by
      have hge : ¬ p.2 < n := by omega
      simp [hf, lt, hge, cfBreak])
    m (s, i) hm
  rw [h, repeat_counter_eq_foldRange n g m i s hm]

/-- A countdown loop from `x` breaks at `0` after `x` trips. -/
example (x : Nat) :
    whileFold x (fun _ => true)
        (fun a : Nat => if a = 0 then .Break a else .Continue (a - 1)) =
      (.Break (iterWhile (fun a => a != 0) (· - 1) (x + 1) x) : ControlFlow Nat Nat) :=
  whileFold_related_iterate (fun a => a != 0) (· - 1) id id (fun _ => True) id _
    (fun a _ ha => ⟨by simp_all, trivial, by simp at ha; change a - 1 < a; omega⟩)
    (fun a _ ha => by simp_all) x trivial

/-- A while-fold with condition `a < 10` and body `a + 1` from `3` returns `Continue 10`. -/
example :
    whileFold (3 : Nat) (fun a => decide (a < 10))
      (fun a => (.Continue (a + 1) : ControlFlow Nat Nat)) = .Continue 10 :=
  (whileFold_related_iterate_cond (fun a => decide (a < 10)) (· + 1) id (fun a => a ≤ 10)
    (fun a => 10 - a) _ (fun a ha hc => ⟨rfl, by simp at hc; omega, by simp at hc; omega⟩)
    3 (by decide)).trans rfl

/-- The Hoare rule: the countdown loop breaks at a value equal to `0`. -/
example (x : Nat) :
    ∃ v, whileFold x (fun _ => true)
        (fun a : Nat => if a = 0 then .Break a else .Continue (a - 1)) = .Break v ∧ v = 0 :=
  whileFold_break_of_measure _ (fun _ => True) (· = 0) id
    (fun a _ => by
      by_cases h : a = 0
      · exact Or.inr ⟨a, by simp [h], h⟩
      · exact Or.inl ⟨a - 1, by simp [h], trivial, by simp only [id]; omega⟩)
    x trivial

end Examples

end Hax
