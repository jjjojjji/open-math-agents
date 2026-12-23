import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R2_H1_R1
import Mathlib

/-!
Step H3: descent below `n` for every `n` in `[42292224, 63263744)` in the 64 residue classes mod 1024.
Write `n = 1024 q + r`. Ten steps of the shortcut map `T x = x / 2` or `(3 x + 1) / 2` send `n` to
`A_r q + B_r` (an affine prefix, proved in general and evaluated for each residue). A
kernel-evaluated checker then follows the `T`-orbit from `A_r q + B_r` until it drops below `n`, for
every residue in the table and every `q` in `[41301, 41301 + 20480)`.
-/

namespace OMA.CollatzR2H1P3

open CollatzConjecture

/-- The shortcut Collatz map, written with kernel primitives. -/
noncomputable def ts (x : ℕ) : ℕ :=
  @Bool.rec (fun _ => ℕ) (Nat.div (Nat.add (Nat.mul (nat_lit 3) x) (nat_lit 1)) (nat_lit 2))
    (Nat.div x (nat_lit 2)) (Nat.beq (Nat.mod x (nat_lit 2)) (nat_lit 0))

lemma ts_even {x : ℕ} (h : x % 2 = 0) : ts x = x / 2 := by
  unfold ts
  show @Bool.rec (fun _ => ℕ) _ _ (Nat.beq (Nat.mod x 2) 0) = _
  rw [show Nat.mod x 2 = 0 from h]
  rfl

lemma ts_odd {x : ℕ} (h : x % 2 = 1) : ts x = (3 * x + 1) / 2 := by
  unfold ts
  show @Bool.rec (fun _ => ℕ) _ _ (Nat.beq (Nat.mod x 2) 0) = _
  rw [show Nat.mod x 2 = 1 from h]
  rfl

lemma ts_spec (x : ℕ) : ∃ i, collatzStep^[i] x = ts x := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · refine ⟨1, ?_⟩
    rw [ts_even h, Function.iterate_one]
    unfold collatzStep
    rw [if_pos (Nat.even_iff.mpr h)]
  · refine ⟨2, ?_⟩
    have h1 : collatzStep x = 3 * x + 1 := by
      unfold collatzStep
      rw [if_neg (by rw [Nat.not_even_iff_odd]; exact Nat.odd_iff.mpr h)]
    have h2 : Even (3 * x + 1) := by rw [Nat.even_iff]; omega
    rw [ts_odd h, Function.iterate_succ_apply, Function.iterate_one, h1]
    unfold collatzStep
    rw [if_pos h2]

lemma ts_iter : ∀ (j x : ℕ), ∃ i, collatzStep^[i] x = ts^[j] x := by
  intro j
  induction j with
  | zero => intro x; exact ⟨0, rfl⟩
  | succ j ih =>
    intro x
    obtain ⟨a, ha⟩ := ts_spec x
    obtain ⟨b, hb⟩ := ih (ts x)
    exact ⟨b + a, by rw [Function.iterate_add_apply, ha, hb, Function.iterate_succ_apply]⟩

/-- `go s k x`: within `k` more `T`-steps from `x` the orbit drops below `s`. -/
noncomputable def go (s : ℕ) (k : ℕ) : ℕ → Bool :=
  @Nat.rec (fun _ => ℕ → Bool) (fun x => Nat.ble (Nat.succ x) s)
    (fun _ ih x => @Bool.rec (fun _ => Bool) (ih (ts x)) true (Nat.ble (Nat.succ x) s)) k

lemma go_sound (s : ℕ) : ∀ (k x : ℕ), go s k x = true → ∃ j, ts^[j] x < s := by
  intro k
  induction k with
  | zero =>
    intro x h
    refine ⟨0, ?_⟩
    have : Nat.ble (Nat.succ x) s = true := h
    simpa [Nat.ble_eq] using this
  | succ k ih =>
    intro x h
    have h' : @Bool.rec (fun _ => Bool) (go s k (ts x)) true (Nat.ble (Nat.succ x) s) = true := h
    cases hb : Nat.ble (Nat.succ x) s with
    | true =>
      refine ⟨0, ?_⟩
      simpa [Nat.ble_eq] using hb
    | false =>
      rw [hb] at h'
      obtain ⟨i, hi⟩ := ih (ts x) h'
      exact ⟨i + 1, by rw [Function.iterate_succ_apply]; exact hi⟩

/-- One step of the affine prefix: `n = M q + C` with `M` even. -/
def ast (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.2 % 2 = 0 then (p.1 / 2, p.2 / 2) else (3 * p.1 / 2, (3 * p.2 + 1) / 2)

lemma ts_aff (M C q : ℕ) (hM : 2 ∣ M) :
    ts (M * q + C) = (ast (M, C)).1 * q + (ast (M, C)).2 := by
  obtain ⟨m, rfl⟩ := hM
  have e : 2 * m * q + C = 2 * (m * q) + C := by ring
  unfold ast
  rcases Nat.mod_two_eq_zero_or_one C with h | h
  · rw [if_pos h, e, ts_even (by omega)]
    simp only
    rw [show 2 * m / 2 = m by omega]
    omega
  · rw [if_neg (by omega), e, ts_odd (by omega)]
    simp only
    rw [show 3 * (2 * m) / 2 = 3 * m by omega, mul_assoc]
    omega

lemma ts_aff_iter : ∀ (j M C q : ℕ), 2 ^ j ∣ M →
    ts^[j] (M * q + C) = (ast^[j] (M, C)).1 * q + (ast^[j] (M, C)).2 := by
  intro j
  induction j with
  | zero => intro M C q _; rfl
  | succ j ih =>
    intro M C q hM
    have h2 : 2 ∣ M := dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero j)) hM
    have hdiv : 2 ^ j ∣ (ast (M, C)).1 := by
      obtain ⟨m, rfl⟩ := hM
      have e : 2 ^ (j + 1) * m = 2 * (2 ^ j * m) := by ring
      unfold ast
      split_ifs
      · simp only
        rw [e, show 2 * (2 ^ j * m) / 2 = 2 ^ j * m by omega]
        exact Dvd.intro m rfl
      · simp only
        rw [e, show 3 * (2 * (2 ^ j * m)) / 2 = 2 ^ j * (3 * m) by
          rw [show 2 ^ j * (3 * m) = 3 * (2 ^ j * m) by ring]; omega]
        exact Dvd.intro (3 * m) rfl
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ts_aff M C q h2]
    exact ih _ _ q hdiv

/-- Residue `r`, prefix data `(A, B)`: the table entries. -/
def Tbl : List (ℕ × ℕ × ℕ) := [
  (27, 6561, 182),
  (31, 6561, 206),
  (47, 2187, 103),
  (63, 2187, 137),
  (71, 2187, 155),
  (91, 6561, 593),
  (103, 6561, 668),
  (111, 6561, 719),
  (127, 6561, 820),
  (155, 2187, 334),
  (159, 19683, 3077),
  (167, 6561, 1079),
  (191, 2187, 410),
  (207, 2187, 445),
  (223, 2187, 479),
  (231, 2187, 496),
  (239, 19683, 4616),
  (251, 6561, 1619),
  (255, 6561, 1640),
  (283, 6561, 1822),
  (303, 2187, 650),
  (319, 6561, 2051),
  (327, 6561, 2105),
  (359, 6561, 2308),
  (383, 2187, 820),
  (411, 2187, 881),
  (415, 6561, 2666),
  (447, 19683, 8612),
  (463, 2187, 992),
  (479, 6561, 3077),
  (487, 2187, 1043),
  (495, 6561, 3179),
  (511, 19683, 9841),
  (539, 2187, 1154),
  (543, 2187, 1162),
  (559, 6561, 3590),
  (603, 2187, 1291),
  (615, 2187, 1316),
  (623, 2187, 1333),
  (639, 19683, 12302),
  (667, 6561, 4283),
  (671, 6561, 4306),
  (679, 2187, 1453),
  (703, 6561, 4511),
  (719, 6561, 4616),
  (743, 6561, 4769),
  (751, 6561, 4819),
  (763, 2187, 1633),
  (767, 19683, 14762),
  (795, 19683, 15308),
  (799, 2187, 1709),
  (831, 2187, 1777),
  (839, 2187, 1795),
  (859, 2187, 1838),
  (871, 19683, 16766),
  (879, 2187, 1880),
  (895, 6561, 5741),
  (927, 2187, 1982),
  (935, 2187, 2000),
  (959, 6561, 6151),
  (991, 2187, 2119),
  (1007, 2187, 2153),
  (1019, 2187, 2180),
  (1023, 59049, 59048)]

lemma tbl_aff : ∀ t ∈ Tbl, ast^[10] (1024, t.1) = (t.2.1, t.2.2) := by decide +kernel

lemma rl_tbl : ∀ r ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,
      239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,
      511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,
      767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ), ∃ t ∈ Tbl, t.1 = r := by decide +kernel

/-- For `n = 1024 q + r`: the `T`-orbit of `A q + B` drops below `n` within 600 steps. -/
noncomputable def okq (r A B q : ℕ) : Bool :=
  go (Nat.add (Nat.mul (nat_lit 1024) q) r) (nat_lit 600) (Nat.add (Nat.mul A q) B)

/-- `okq` for every `q` in `[lo, lo + 2 ^ k)`. -/
noncomputable def rngq (r A B : ℕ) (k : ℕ) : ℕ → Bool :=
  @Nat.rec (fun _ => ℕ → Bool) (okq r A B)
    (fun k ih lo => @Bool.rec (fun _ => Bool) false (ih (Nat.add lo (Nat.pow (nat_lit 2) k))) (ih lo)) k

lemma rngq_sound (r A B : ℕ) : ∀ (k lo : ℕ), rngq r A B k lo = true →
    ∀ q, lo ≤ q → q < lo + 2 ^ k → okq r A B q = true := by
  intro k
  induction k with
  | zero =>
    intro lo h q h1 h2
    have : q = lo := by simp at h2; omega
    subst this
    exact h
  | succ k ih =>
    intro lo h q h1 h2
    have h' : @Bool.rec (fun _ => Bool) false (rngq r A B k (Nat.add lo (Nat.pow 2 k)))
        (rngq r A B k lo) = true := h
    cases ha : rngq r A B k lo with
    | false =>
      rw [ha] at h'
      exact absurd (show false = true from h') Bool.false_ne_true
    | true =>
      rw [ha] at h'
      have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
      by_cases hn : q < lo + 2 ^ k
      · exact ih lo ha q h1 hn
      · have hb : rngq r A B k (lo + 2 ^ k) = true := h'
        exact ih (lo + 2 ^ k) hb q (by omega) (by omega)

lemma two_sound (r A B lo k1 k2 : ℕ) (h1 : rngq r A B k1 lo = true)
    (h2 : rngq r A B k2 (lo + 2 ^ k1) = true) :
    ∀ q, lo ≤ q → q < lo + 2 ^ k1 + 2 ^ k2 → okq r A B q = true := by
  intro q hq1 hq2
  by_cases hq : q < lo + 2 ^ k1
  · exact rngq_sound _ _ _ k1 lo h1 q hq1 hq
  · exact rngq_sound _ _ _ k2 (lo + 2 ^ k1) h2 q (by omega) (by omega)

lemma ok_desc (r A B q : ℕ) (h : okq r A B q = true) (hab : ast^[10] (1024, r) = (A, B)) :
    ∃ i, collatzStep^[i] (1024 * q + r) < 1024 * q + r := by
  have hg : go (1024 * q + r) 600 (A * q + B) = true := h
  obtain ⟨j, hj⟩ := go_sound _ _ _ hg
  have haff := ts_aff_iter 10 1024 r q (by norm_num)
  rw [hab] at haff
  obtain ⟨i, hi⟩ := ts_iter (j + 10) (1024 * q + r)
  refine ⟨i, ?_⟩
  rw [hi, Function.iterate_add_apply, haff]
  exact hj

set_option maxHeartbeats 0 in
theorem ck0a : rngq 27 6561 182 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck0b : rngq 27 6561 182 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck1a : rngq 31 6561 206 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck1b : rngq 31 6561 206 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck2a : rngq 47 2187 103 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck2b : rngq 47 2187 103 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck3a : rngq 63 2187 137 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck3b : rngq 63 2187 137 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck4a : rngq 71 2187 155 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck4b : rngq 71 2187 155 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck5a : rngq 91 6561 593 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck5b : rngq 91 6561 593 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck6a : rngq 103 6561 668 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck6b : rngq 103 6561 668 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck7a : rngq 111 6561 719 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck7b : rngq 111 6561 719 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck8a : rngq 127 6561 820 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck8b : rngq 127 6561 820 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck9a : rngq 155 2187 334 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck9b : rngq 155 2187 334 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck10a : rngq 159 19683 3077 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck10b : rngq 159 19683 3077 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck11a : rngq 167 6561 1079 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck11b : rngq 167 6561 1079 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck12a : rngq 191 2187 410 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck12b : rngq 191 2187 410 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck13a : rngq 207 2187 445 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck13b : rngq 207 2187 445 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck14a : rngq 223 2187 479 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck14b : rngq 223 2187 479 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck15a : rngq 231 2187 496 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck15b : rngq 231 2187 496 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck16a : rngq 239 19683 4616 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck16b : rngq 239 19683 4616 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck17a : rngq 251 6561 1619 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck17b : rngq 251 6561 1619 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck18a : rngq 255 6561 1640 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck18b : rngq 255 6561 1640 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck19a : rngq 283 6561 1822 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck19b : rngq 283 6561 1822 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck20a : rngq 303 2187 650 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck20b : rngq 303 2187 650 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck21a : rngq 319 6561 2051 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck21b : rngq 319 6561 2051 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck22a : rngq 327 6561 2105 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck22b : rngq 327 6561 2105 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck23a : rngq 359 6561 2308 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck23b : rngq 359 6561 2308 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck24a : rngq 383 2187 820 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck24b : rngq 383 2187 820 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck25a : rngq 411 2187 881 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck25b : rngq 411 2187 881 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck26a : rngq 415 6561 2666 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck26b : rngq 415 6561 2666 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck27a : rngq 447 19683 8612 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck27b : rngq 447 19683 8612 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck28a : rngq 463 2187 992 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck28b : rngq 463 2187 992 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck29a : rngq 479 6561 3077 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck29b : rngq 479 6561 3077 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck30a : rngq 487 2187 1043 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck30b : rngq 487 2187 1043 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck31a : rngq 495 6561 3179 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck31b : rngq 495 6561 3179 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck32a : rngq 511 19683 9841 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck32b : rngq 511 19683 9841 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck33a : rngq 539 2187 1154 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck33b : rngq 539 2187 1154 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck34a : rngq 543 2187 1162 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck34b : rngq 543 2187 1162 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck35a : rngq 559 6561 3590 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck35b : rngq 559 6561 3590 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck36a : rngq 603 2187 1291 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck36b : rngq 603 2187 1291 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck37a : rngq 615 2187 1316 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck37b : rngq 615 2187 1316 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck38a : rngq 623 2187 1333 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck38b : rngq 623 2187 1333 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck39a : rngq 639 19683 12302 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck39b : rngq 639 19683 12302 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck40a : rngq 667 6561 4283 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck40b : rngq 667 6561 4283 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck41a : rngq 671 6561 4306 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck41b : rngq 671 6561 4306 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck42a : rngq 679 2187 1453 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck42b : rngq 679 2187 1453 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck43a : rngq 703 6561 4511 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck43b : rngq 703 6561 4511 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck44a : rngq 719 6561 4616 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck44b : rngq 719 6561 4616 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck45a : rngq 743 6561 4769 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck45b : rngq 743 6561 4769 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck46a : rngq 751 6561 4819 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck46b : rngq 751 6561 4819 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck47a : rngq 763 2187 1633 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck47b : rngq 763 2187 1633 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck48a : rngq 767 19683 14762 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck48b : rngq 767 19683 14762 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck49a : rngq 795 19683 15308 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck49b : rngq 795 19683 15308 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck50a : rngq 799 2187 1709 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck50b : rngq 799 2187 1709 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck51a : rngq 831 2187 1777 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck51b : rngq 831 2187 1777 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck52a : rngq 839 2187 1795 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck52b : rngq 839 2187 1795 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck53a : rngq 859 2187 1838 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck53b : rngq 859 2187 1838 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck54a : rngq 871 19683 16766 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck54b : rngq 871 19683 16766 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck55a : rngq 879 2187 1880 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck55b : rngq 879 2187 1880 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck56a : rngq 895 6561 5741 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck56b : rngq 895 6561 5741 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck57a : rngq 927 2187 1982 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck57b : rngq 927 2187 1982 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck58a : rngq 935 2187 2000 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck58b : rngq 935 2187 2000 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck59a : rngq 959 6561 6151 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck59b : rngq 959 6561 6151 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck60a : rngq 991 2187 2119 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck60b : rngq 991 2187 2119 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck61a : rngq 1007 2187 2153 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck61b : rngq 1007 2187 2153 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck62a : rngq 1019 2187 2180 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck62b : rngq 1019 2187 2180 12 (41301 + 2 ^ 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck63a : rngq 1023 59049 59048 14 41301 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck63b : rngq 1023 59049 59048 12 (41301 + 2 ^ 14) = true := by decide +kernel

/-- Every table entry passes both blocks. -/
lemma hall : ∀ t ∈ Tbl, rngq t.1 t.2.1 t.2.2 14 41301 = true ∧
    rngq t.1 t.2.1 t.2.2 12 (41301 + 2 ^ 14) = true := by
  intro t ht
  unfold Tbl at ht
  fin_cases ht
  · exact ⟨ck0a, ck0b⟩
  · exact ⟨ck1a, ck1b⟩
  · exact ⟨ck2a, ck2b⟩
  · exact ⟨ck3a, ck3b⟩
  · exact ⟨ck4a, ck4b⟩
  · exact ⟨ck5a, ck5b⟩
  · exact ⟨ck6a, ck6b⟩
  · exact ⟨ck7a, ck7b⟩
  · exact ⟨ck8a, ck8b⟩
  · exact ⟨ck9a, ck9b⟩
  · exact ⟨ck10a, ck10b⟩
  · exact ⟨ck11a, ck11b⟩
  · exact ⟨ck12a, ck12b⟩
  · exact ⟨ck13a, ck13b⟩
  · exact ⟨ck14a, ck14b⟩
  · exact ⟨ck15a, ck15b⟩
  · exact ⟨ck16a, ck16b⟩
  · exact ⟨ck17a, ck17b⟩
  · exact ⟨ck18a, ck18b⟩
  · exact ⟨ck19a, ck19b⟩
  · exact ⟨ck20a, ck20b⟩
  · exact ⟨ck21a, ck21b⟩
  · exact ⟨ck22a, ck22b⟩
  · exact ⟨ck23a, ck23b⟩
  · exact ⟨ck24a, ck24b⟩
  · exact ⟨ck25a, ck25b⟩
  · exact ⟨ck26a, ck26b⟩
  · exact ⟨ck27a, ck27b⟩
  · exact ⟨ck28a, ck28b⟩
  · exact ⟨ck29a, ck29b⟩
  · exact ⟨ck30a, ck30b⟩
  · exact ⟨ck31a, ck31b⟩
  · exact ⟨ck32a, ck32b⟩
  · exact ⟨ck33a, ck33b⟩
  · exact ⟨ck34a, ck34b⟩
  · exact ⟨ck35a, ck35b⟩
  · exact ⟨ck36a, ck36b⟩
  · exact ⟨ck37a, ck37b⟩
  · exact ⟨ck38a, ck38b⟩
  · exact ⟨ck39a, ck39b⟩
  · exact ⟨ck40a, ck40b⟩
  · exact ⟨ck41a, ck41b⟩
  · exact ⟨ck42a, ck42b⟩
  · exact ⟨ck43a, ck43b⟩
  · exact ⟨ck44a, ck44b⟩
  · exact ⟨ck45a, ck45b⟩
  · exact ⟨ck46a, ck46b⟩
  · exact ⟨ck47a, ck47b⟩
  · exact ⟨ck48a, ck48b⟩
  · exact ⟨ck49a, ck49b⟩
  · exact ⟨ck50a, ck50b⟩
  · exact ⟨ck51a, ck51b⟩
  · exact ⟨ck52a, ck52b⟩
  · exact ⟨ck53a, ck53b⟩
  · exact ⟨ck54a, ck54b⟩
  · exact ⟨ck55a, ck55b⟩
  · exact ⟨ck56a, ck56b⟩
  · exact ⟨ck57a, ck57b⟩
  · exact ⟨ck58a, ck58b⟩
  · exact ⟨ck59a, ck59b⟩
  · exact ⟨ck60a, ck60b⟩
  · exact ⟨ck61a, ck61b⟩
  · exact ⟨ck62a, ck62b⟩
  · exact ⟨ck63a, ck63b⟩

end OMA.CollatzR2H1P3

open OMA.CollatzR2H1P3 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R2_H1_R1.H3 := by
  unfold OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R2_H1_R1.H3
  intro n k o e hlo hhi hr _ _ _ _ _ _ _ _ _
  obtain ⟨t, ht, htr⟩ := rl_tbl _ hr
  obtain ⟨c1, c2⟩ := hall t ht
  have hq := two_sound _ _ _ 41301 14 12 c1 c2 (n / 1024) (by omega) (by norm_num; omega)
  obtain ⟨i, hi⟩ := ok_desc t.1 t.2.1 t.2.2 (n / 1024) hq (tbl_aff t ht)
  have hn : 1024 * (n / 1024) + t.1 = n := by rw [htr]; omega
  rw [hn] at hi
  exact ⟨i, hi⟩
