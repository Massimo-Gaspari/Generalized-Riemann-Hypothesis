/-
The squeeze at the heart of the proof, as a statement about nine real numbers. Imports Mathlib only.
(Our own extraction from `star_inequality` in src/New/Main.lean of lsernau/grh-lean; the mathematics is Alpöge's.)

One covolume is bounded from both sides. Per row, the upper bound is `h = hMain - mRem + L`; the lower bound is
`hMain - 3 L`. The main term `hMain` cancels and what is left bounds the prime sum `mRem`.
  d       dimension of the space of rows            n   number of independent rows found   (Theorem B: n ≥ (1 - 4/b²) d)
  hMain   main height per row                       mRem  m × (prime sum minus its expected value)
  L       unit of error, f a log⁴ b                 δ   log of the index                    (Theorems A, B)
-/
import Mathlib

theorem squeeze {d n hMain mRem L δ b x budget : ℝ}
    (d0 : 0 < d) (b0 : 0 < b) (x0 : 0 ≤ x) (nd : n ≤ d)
    -- Theorem C (lower bound, product formula): the n rows cannot all be short
    (lower : d * (hMain - 3 * L) ≤ n * (hMain - mRem + L) + 2 * δ)
    -- Theorem B (enough rows) and the index bound from Theorems A, B
    (enough : (1 - 4 / b ^ 2) * d ≤ n)
    (index : δ ≤ 5 * d * Real.log (1 + b ^ 2) * budget)
    -- crude a priori bound on the height per row
    (crude : -(hMain - mRem + L) ≤ b ^ 2 * x ^ 99) :
    mRem ≤ 4 * L + 4 * x ^ 99 + 10 * Real.log (1 + b ^ 2) * budget := by
  have hb : b ^ 2 ≠ 0 := by positivity
  have gap : d - n ≤ 4 / b ^ 2 * d := by linarith
  have gap0 : 0 ≤ d - n := by linarith
  have rhs0 : 0 ≤ b ^ 2 * x ^ 99 := by positivity
  -- the missing rows cost at most a share 4/b² of the crude bound
  have miss : (d - n) * -(hMain - mRem + L) ≤ 4 * d * x ^ 99 := calc
    _ ≤ (d - n) * (b ^ 2 * x ^ 99) := mul_le_mul_of_nonneg_left crude gap0
    _ ≤ 4 / b ^ 2 * d * (b ^ 2 * x ^ 99) := mul_le_mul_of_nonneg_right gap rhs0
    _ = 4 * d * x ^ 99 := by field_simp
  have both : d * (hMain - 3 * L) ≤
      d * (hMain - mRem + L + 4 * x ^ 99 + 10 * Real.log (1 + b ^ 2) * budget) := by nlinarith
  linarith [le_of_mul_le_mul_left both d0]

#print axioms squeeze
