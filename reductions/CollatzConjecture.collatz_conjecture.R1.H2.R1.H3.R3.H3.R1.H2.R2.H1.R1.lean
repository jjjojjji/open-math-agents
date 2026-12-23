import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R2

-- Reduction CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.H3.R1.H2.R2.H1.R1 of step CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.H3.R1.H2.R2.H1
-- Credit: @jjjojjji

/-!
# Range split of the finite check `R1.H2.R1.H3.R3.H3.R1.H2.R2.H1`

The step asks for a descent below `n` for every `n` in `[350000, 80497519)` in the 64 residue
classes mod `1024` that survive the 10-step Terras sieve (about 5 million integers). A single
kernel check of the whole range is too close to the checker's 30-minute limit, so the range is
split into four pieces of `20480 * 1024` integers each (the last one shorter). Each piece is
the same statement on a sub-interval, small enough for one kernel-evaluated descent check.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R2_H1_R1

open CollatzConjecture

/-- The parent statement on `[350000, 21320704)`. -/
def H1 : Prop :=
  ∀ n k o e : ℕ,
    350000 ≤ n → n < 21320704 →
    n % 1024 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,
      239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,
      511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,
      767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ) →
    1636 ≤ o → 2593 ≤ e → 4229 ≤ k → o + e = k →
    1054 * o < 665 * e →
    971 * e < 1539 * o →
    3 ^ o < 2 ^ e →
    2 ^ e * n ^ o ≤ (3 * n + 1) ^ o →
    collatzStep^[k] n = n →
    ∃ i : ℕ, collatzStep^[i] n < n

/-- The parent statement on `[21320704, 42292224)`. -/
def H2 : Prop :=
  ∀ n k o e : ℕ,
    21320704 ≤ n → n < 42292224 →
    n % 1024 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,
      239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,
      511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,
      767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ) →
    1636 ≤ o → 2593 ≤ e → 4229 ≤ k → o + e = k →
    1054 * o < 665 * e →
    971 * e < 1539 * o →
    3 ^ o < 2 ^ e →
    2 ^ e * n ^ o ≤ (3 * n + 1) ^ o →
    collatzStep^[k] n = n →
    ∃ i : ℕ, collatzStep^[i] n < n

/-- The parent statement on `[42292224, 63263744)`. -/
def H3 : Prop :=
  ∀ n k o e : ℕ,
    42292224 ≤ n → n < 63263744 →
    n % 1024 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,
      239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,
      511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,
      767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ) →
    1636 ≤ o → 2593 ≤ e → 4229 ≤ k → o + e = k →
    1054 * o < 665 * e →
    971 * e < 1539 * o →
    3 ^ o < 2 ^ e →
    2 ^ e * n ^ o ≤ (3 * n + 1) ^ o →
    collatzStep^[k] n = n →
    ∃ i : ℕ, collatzStep^[i] n < n

/-- The parent statement on `[63263744, 80497519)`. -/
def H4 : Prop :=
  ∀ n k o e : ℕ,
    63263744 ≤ n → n < 80497519 →
    n % 1024 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,
      239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,
      511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,
      767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ) →
    1636 ≤ o → 2593 ≤ e → 4229 ≤ k → o + e = k →
    1054 * o < 665 * e →
    971 * e < 1539 * o →
    3 ^ o < 2 ^ e →
    2 ^ e * n ^ o ≤ (3 * n + 1) ^ o →
    collatzStep^[k] n = n →
    ∃ i : ℕ, collatzStep^[i] n < n

theorem main : H1 → H2 → H3 → H4 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R2.H1 := by
  intro h1 h2 h3 h4
  unfold OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R2.H1
  intro n k o e hlo hhi hr ho he hk hsum hf hg hl hu hcyc
  by_cases c1 : n < 21320704
  · exact h1 n k o e hlo c1 hr ho he hk hsum hf hg hl hu hcyc
  by_cases c2 : n < 42292224
  · exact h2 n k o e (by omega) c2 hr ho he hk hsum hf hg hl hu hcyc
  by_cases c3 : n < 63263744
  · exact h3 n k o e (by omega) c3 hr ho he hk hsum hf hg hl hu hcyc
  exact h4 n k o e (by omega) hhi hr ho he hk hsum hf hg hl hu hcyc

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R2_H1_R1
