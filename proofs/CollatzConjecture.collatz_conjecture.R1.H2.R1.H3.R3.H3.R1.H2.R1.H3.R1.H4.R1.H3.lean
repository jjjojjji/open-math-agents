import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R1_H4_R1
import Mathlib

/-!
Step H3: every `n` in `[2735000, 3350000)` eventually drops below itself under `collatzStep`.
The sieve hypothesis of the step is not needed. A kernel-evaluated checker (raw recursors and
`Nat` primitives only) runs the Collatz orbit of every `n` in `[2735000, 2735000 + 2 ^ 20)` until it
drops below `n`; three soundness lemmas turn a `true` result into the statement.
-/

namespace OMA.CollatzFiniteH3

open CollatzConjecture

/-- Fast Collatz step for kernel evaluation. -/
noncomputable def cs (x : ℕ) : ℕ :=
  @Bool.rec (fun _ => ℕ) (Nat.add (Nat.mul (nat_lit 3) x) (nat_lit 1)) (Nat.div x (nat_lit 2))
    (Nat.beq (Nat.mod x (nat_lit 2)) (nat_lit 0))

/-- `go s k x`: within `k` more steps from `x` the orbit drops below `s`. -/
noncomputable def go (s : ℕ) (k : ℕ) : ℕ → Bool :=
  @Nat.rec (fun _ => ℕ → Bool) (fun x => Nat.ble (Nat.succ x) s)
    (fun _ ih x => @Bool.rec (fun _ => Bool) (ih (cs x)) true (Nat.ble (Nat.succ x) s)) k

/-- The orbit of `s` drops below `s` within 1000 steps. -/
noncomputable def ok (s : ℕ) : Bool := go s (nat_lit 1000) (cs s)

/-- Every `n` in `[lo, lo + 2 ^ k)` is `ok`. -/
noncomputable def rng (k : ℕ) : ℕ → Bool :=
  @Nat.rec (fun _ => ℕ → Bool) ok
    (fun k ih lo => @Bool.rec (fun _ => Bool) false (ih (Nat.add lo (Nat.pow (nat_lit 2) k))) (ih lo)) k

lemma cs_eq (x : ℕ) : cs x = collatzStep x := by
  unfold cs collatzStep
  rcases Nat.even_or_odd x with h | h
  · have h0 : Nat.mod x 2 = 0 := Nat.even_iff.mp h
    rw [if_pos h]
    show @Bool.rec (fun _ => ℕ) _ _ (Nat.beq (Nat.mod x 2) 0) = _
    rw [h0]
    rfl
  · have h1 : Nat.mod x 2 = 1 := Nat.odd_iff.mp h
    rw [if_neg (Nat.not_even_iff_odd.mpr h)]
    show @Bool.rec (fun _ => ℕ) _ _ (Nat.beq (Nat.mod x 2) 0) = _
    rw [h1]
    rfl

lemma go_sound (s : ℕ) : ∀ (k x : ℕ), go s k x = true → ∃ i, collatzStep^[i] x < s := by
  intro k
  induction k with
  | zero =>
    intro x h
    refine ⟨0, ?_⟩
    have : Nat.ble (Nat.succ x) s = true := h
    simpa [Nat.ble_eq] using this
  | succ k ih =>
    intro x h
    have h' : @Bool.rec (fun _ => Bool) (go s k (cs x)) true (Nat.ble (Nat.succ x) s) = true := h
    cases hb : Nat.ble (Nat.succ x) s with
    | true =>
      refine ⟨0, ?_⟩
      simpa [Nat.ble_eq] using hb
    | false =>
      rw [hb] at h'
      obtain ⟨i, hi⟩ := ih (cs x) h'
      refine ⟨i + 1, ?_⟩
      rw [Function.iterate_succ_apply, ← cs_eq]
      exact hi

lemma ok_sound (s : ℕ) (h : ok s = true) : ∃ i, collatzStep^[i] s < s := by
  obtain ⟨i, hi⟩ := go_sound s _ _ h
  refine ⟨i + 1, ?_⟩
  rw [Function.iterate_succ_apply, ← cs_eq]
  exact hi

lemma rng_sound : ∀ (k lo : ℕ), rng k lo = true → ∀ n, lo ≤ n → n < lo + 2 ^ k → ok n = true := by
  intro k
  induction k with
  | zero =>
    intro lo h n h1 h2
    have : n = lo := by simp at h2; omega
    subst this
    exact h
  | succ k ih =>
    intro lo h n h1 h2
    have h' : @Bool.rec (fun _ => Bool) false (rng k (Nat.add lo (Nat.pow 2 k))) (rng k lo) = true := h
    cases ha : rng k lo with
    | false =>
      rw [ha] at h'
      exact absurd (show false = true from h') Bool.false_ne_true
    | true =>
      rw [ha] at h'
      have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
      by_cases hn : n < lo + 2 ^ k
      · exact ih lo ha n h1 hn
      · have hb : rng k (lo + 2 ^ k) = true := h'
        exact ih (lo + 2 ^ k) hb n (by omega) (by omega)

set_option maxRecDepth 100000 in
theorem check : rng (nat_lit 20) (nat_lit 2735000) = true := by decide +kernel

end OMA.CollatzFiniteH3

open OMA.CollatzFiniteH3 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R1_H4_R1.H3 := by
  unfold OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R1_H4_R1.H3
  intro n h1 h2 _
  exact ok_sound n (rng_sound 20 2735000 check n h1 (by norm_num; omega))
