/-
The game in miniature. Imports Mathlib only; independent of the GRH library.

Prover picks a polynomial P with integer coefficients and degree < N (a "form"). Two facts collide:
  integral:  lcm(1..N) · ∫₀¹ P is an integer, so if it is positive it is at least 1;
  short:     if P ≤ e^{-h} on [0,1], the integral is at most e^{-h}.
Hence h ≤ log lcm(1..N) = ψ(N): every short integral form forces a one-sided bound on a prime sum.
With P = (x(1-x))ⁿ this is Nair's proof of Chebyshev's bound ψ(2n+1) ≥ n log 4.
(Gelfond–Schnirelman 1936, Nair 1982. The mathematics is classical; this file is our own write-up.)
-/
import Mathlib

open Polynomial Chebyshev

/-- Integrality: the denominators of `∫₀¹ P` are cleared by `lcm(1..N)`. -/
theorem toy_integral {N : ℕ} {P : ℤ[X]} (hP : P.natDegree < N) :
    ∃ z : ℤ, (Nat.lcmUpto N : ℝ) * ∫ x in (0 : ℝ)..1, aeval x P = z := by
  have key : ∫ x in (0 : ℝ)..1, aeval x P =
      ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i : ℝ) / (i + 1) := by
    simp_rw [aeval_eq_sum_range, zsmul_eq_mul]
    rw [intervalIntegral.integral_finsetSum fun i _ ↦ (by fun_prop : Continuous fun x : ℝ ↦
      (P.coeff i : ℝ) * x ^ i).intervalIntegrable _ _]
    simp [integral_pow, div_eq_mul_inv]
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * ((Nat.lcmUpto N / (i + 1) : ℕ) : ℤ), ?_⟩
  rw [key, Finset.mul_sum]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hd : i + 1 ∣ Nat.lcmUpto N := Finset.dvd_lcm (f := id) (by
    simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega)
  rw [Nat.cast_div hd (by positivity)]
  push_cast
  field_simp

/-- The squeeze in miniature: one short integral form bounds the prime sum `ψ` from below. -/
theorem toy_squeeze {N : ℕ} {P : ℤ[X]} (hP : P.natDegree < N) {h : ℝ}
    (pos : 0 < ∫ x in (0 : ℝ)..1, aeval x P)
    (short : ∀ x ∈ Set.Icc (0 : ℝ) 1, aeval x P ≤ Real.exp (-h)) : h ≤ ψ N := by
  obtain ⟨z, hz⟩ := toy_integral hP
  have L0 : (0 : ℝ) < Nat.lcmUpto N := mod_cast Nat.lcmUpto_pos N
  -- a positive integer is at least 1
  have z1 : (1 : ℝ) ≤ z := by
    have : (0 : ℝ) < z := hz ▸ mul_pos L0 pos
    exact mod_cast (by exact_mod_cast this : 0 < z)
  have cont : Continuous fun x : ℝ ↦ aeval x P := by
    simp_rw [aeval_eq_sum_range]; fun_prop
  have up : ∫ x in (0 : ℝ)..1, aeval x P ≤ Real.exp (-h) := by
    have := intervalIntegral.integral_mono_on zero_le_one (cont.intervalIntegrable 0 1)
      (by simp : IntervalIntegrable (fun _ : ℝ ↦ Real.exp (-h)) MeasureTheory.volume 0 1) short
    simpa using this
  have one : (1 : ℝ) ≤ Nat.lcmUpto N * Real.exp (-h) := by
    rw [← hz] at z1; exact z1.trans (mul_le_mul_of_nonneg_left up L0.le)
  rw [psi_eq_log_lcmUpto, Real.le_log_iff_exp_le L0]
  have := mul_le_mul_of_nonneg_right one (Real.exp_pos h).le
  rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at this

/-- Nair's move: `P = (x(1-x))ⁿ`. Chebyshev's lower bound follows. -/
theorem nair (n : ℕ) : n * Real.log 4 ≤ ψ (2 * n + 1 : ℕ) := by
  have ev (x : ℝ) : aeval x ((X * (1 - X)) ^ n : ℤ[X]) = (x * (1 - x)) ^ n := by simp
  refine toy_squeeze (P := (X * (1 - X)) ^ n) ?_ ?_ fun x hx ↦ ?_
  · refine (natDegree_pow_le.trans (Nat.mul_le_mul_left n ?_)).trans_lt (by omega : n * 2 < 2 * n + 1)
    exact natDegree_mul_le.trans (by
      have : (1 - X : ℤ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
      have := natDegree_X_le (R := ℤ); omega)
  · simp_rw [ev]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ((by fun_prop : Continuous fun x : ℝ ↦
      (x * (1 - x)) ^ n).intervalIntegrable _ _) (fun x hx ↦ ?_) zero_lt_one
    exact pow_pos (mul_pos hx.1 (by linarith [hx.2])) n
  · have e4 : Real.exp (-(n * Real.log 4)) = ((4 : ℝ)⁻¹) ^ n := by
      rw [← mul_neg, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num)]
    have h0 : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (by linarith [hx.2])
    have h4 : x * (1 - x) ≤ (4 : ℝ)⁻¹ := by nlinarith [sq_nonneg (x - 1 / 2)]
    rw [ev, e4]
    exact pow_le_pow_left₀ h0 h4 n

#print axioms toy_squeeze
#print axioms nair
