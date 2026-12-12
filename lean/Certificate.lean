/-
Certificate for the paper "Anatomy of a Formal Proof of the Generalized Riemann Hypothesis" (lsernau/grh-lean @72fead1).
Part 1 re-derives the inequality (⋆) from `squeeze` (Squeeze.lean, Mathlib only) and four library inputs.
Part 2 restates the main statements of the paper; each is closed by the library theorem of that name, so the kernel
confirms that the statements printed in the paper are the ones that were proved. The statements, and the proof in
Part 3, are taken from that library (Apache License 2.0; see NOTICE).
-/
import Main
import Squeeze

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module

/-- (⋆) from the squeeze. Inputs: `exists_family_covolumeSq_le` (Theorems A and B), `integral_forms_long`
(Theorem C), `abs_mainHeight_add_remainder_le` (crude bound), `le_of_hasLogBound` (comparison of scales). -/
theorem star_from_squeeze {P} {D : Data P} : D.m * D.remainder ≤ D.logB ^ 2 * D.budget :=
  D.exists_family_covolumeSq_le.elim fun n ⟨y, i, big, ⟨δ, index, I⟩, short⟩ ↦ by
  have d0 : (0 : ℝ) < D.rowDim := mod_cast D.finrank_rows_ne_zero.pos
  have nd : (n : ℝ) ≤ D.rowDim := mod_cast Fintype.card_fin n ▸ i.fintype_card_le_finrank
  have crude : -(D.mainHeight - D.m * D.remainder + D.logB * D.budget) ≤ D.b ^ 2 * D.x ^ 99 := by
    grw [← abs_mainHeight_add_remainder_le, ← neg_le_abs, ← le_abs_self,
      ← (HasLogBound.pos D : 0 < D.logB * D.budget)]
    simp
  have lower : D.rowDim * (D.mainHeight - 3 * (D.logB * D.budget)) ≤
      n * (D.mainHeight - D.m * D.remainder + D.logB * D.budget) + 2 * δ :=
    integral_forms_long i big I short
  exact (squeeze d0 (HasLogBound.pos D) (HasLogBound.pos D).le nd lower big index crude).trans
    D.le_of_hasLogBound

/-! Part 2. The main statements (as printed in the paper). -/

/-- S1. Landau's one-sided criterion. -/
example {M} [NeZero M] {a : ZMod M} {β : ℝ} (hβ : 1 / 2 < β) (ha : IsUnit a)
    (h : ∀ d : Nat.Primes, d = a → (d.1 % 8 = 7 ∧ M.Coprime d) ∧
      ∀ᶠ x in atTop, primeError d M x ≤ x ^ (β - 1))
    (ρ : ℂ) (hρ : β < ρ.re) (χ : DirichletCharacter ℂ M) : entireL χ ρ ≠ 0 :=
  entireL_ne_zero_of_primeError_le hβ ha h ρ hρ χ

/-- S2. The one-sided prime bound: the main theorem of the argument. -/
example (P : Parameters) {ε : ℝ} (h : 0 < ε / 6 ∧ ε < 1 / 100) :
    ∀ᶠ x in atTop, primeError P.d P.N₀ x ≤ x ^ (8 * ε + 2⁻¹ - 1) :=
  eventually_primeError_le_rpow P h

/-- S3. The inequality (⋆). -/
example {P} {D : Data P} : D.m * D.remainder ≤ D.logB ^ 2 * D.budget := star_inequality

/-- S4. GRH, half-plane form, then the two statements on the critical line. -/
example : DirichletLNonvanishingRightOfHalf := New.grh
example : DirichletLZerosOnLine := New.zeros_on_line New.grh
example : RiemannZetaZerosOnLine := New.zeta_zeros_on_line New.grh
example : RiemannHypothesis := riemannHypothesis

/-! Part 3. The top of the proof, re-derived: GRH from S1 (Landau) and S2 (prime bound) alone. Given a zero ρ with
Re ρ > 1/2 of L(s, χ), χ mod q: put ε = (min(Re ρ, 1) − 1/2)/51, lift χ to the modulus N₀ = 18480 q, take the
class a = N₀/2 − 1 (a² = 1), and apply S2 to every prime d in that class. -/
theorem grh_from_bound : DirichletLNonvanishingRightOfHalf := fun q _ χ ρ hρ pole zero ↦ by
  set ε := (ρ.re ⊓ 1 - 2⁻¹) / 51
  have induced : entireL (χ.changeLevel (dvd_mul_left q 18480)) ρ = 0 := by
    rw [entireL]
    grind [LFunction_changeLevel, changeLevel_eq_one_iff]
  refine entireL_ne_zero_of_primeError_le (β := 8 * ε + 2⁻¹) (by grind)
    (.of_mul_eq_one (9240 * q - 1) (by grind [natCast_self (18480 * q)]) :
    IsUnit (9240 * q - 1 : ZMod (_ * q))) (fun d h ↦ ?_) ρ (by grind) _ induced
  let P := mk _ d ⟨q, rfl⟩ d.2 (by
    simp [← natCast_eq_zero_iff, h]; norm_cast; simp [↓natCast_eq_zero_iff, ← mul_assoc,
      mul_dvd_mul_iff_right])
  exact ⟨⟨P.instHeegD.2, (P.coprime_N₁_d 0).coprime_mul_right⟩,
    eventually_primeError_le_rpow P (by grind)⟩

/-! Part 4. Theorems A and B, statements as printed in Section 8 of the paper. (Theorem C is used with its full
statement in `star_from_squeeze` above.) -/

/-- Theorem A, short forms. -/
example {P} {D : Data P} : ∃ q > (0 : ℚ), ∃ B, B = (q : ℂ) • D.projectedPoincare ∧ (∃ S ⊆
    D.integralRamified, Submodule.span ℂ S = ⊤ ∧ ∀ φ ∈ S, ∀ s σ, (D.Θ 1 (B s φ)).normSqAt σ ≤
    exp (D.mainHeight - D.m * D.remainder + D.logB * D.budget)) ∧ ∀ (t : Finset D.G) n (y : Fin n → _),
    (∀ i, y i ∈ Set.image2 (B ·) t D.integralRamified) →
    D.IndexLe y (#t * finrank ℂ D.Column * D.budget) := D.short_forms

/-- Theorem B, enough forms. -/
example {P} {D : Data P} : 0 < finrank ℂ D.Column ∧ 0 < D.rowDim ∧
    ∃ t, #t * finrank ℂ D.Column ≤ 5 * D.rowDim * log (1 + D.b ^ 2) ∧ (1 - 4 / D.b ^ 2) * D.rowDim ≤
    finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range) := D.enough_forms

/-! Part 5. The three inputs of the Landau criterion (S1), statements as printed in the paper. -/

/-- L1. The remainder is polar, with the residue of the paper. -/
example {d M : ℕ} [Fact d.Prime] [NeZero M] (hd : d % 8 = 7) (h : M.Coprime d) :
    IsPolar (primeError d M ·.exp) fun s ↦
      (∑ ξ, (analyticOrderNatAt (@entireL M _ ξ) s - analyticOrderNatAt (entireL (quadTwist ξ d)) s : ℂ))
        / Nat.totient M / (s * (1 - s)) := isPolar_primeError hd h

/-- L2. Landau's lemma. -/
example {E : ℝ → ℝ} {r : ℂ → ℂ} (h : IsPolar E r) {β : ℝ} (hβ : 0 < β) (hr : ∀ x : ℝ, β < x → 0 ≤ (r x).re)
    (hw : ∀ᶠ v in atTop, E v ≤ Real.exp ((β - 1) * v)) {ρ : ℂ} (hρ : β < ρ.re) : r ρ = 0 :=
  h.landau hβ hr hw hρ

/-- L3. A prime of the class whose quadratic twists have no zero in a box. -/
example {N : ℕ} [NeZero N] {β : ℝ} (y : ℝ) {a : ZMod N} (hβ : 1 / 2 < β) (ha : IsUnit a)
    (H : ∀ d : Nat.Primes, d = a → d.1 % 8 = 7 ∧ N.Coprime d) :
    ∃ d : Nat.Primes, d = a ∧ ∀ (ξ : DirichletCharacter ℂ N) (s : ℂ), β ≤ s.re → |s.im| ≤ y →
      entireL (quadTwist ξ d) s ≠ 0 := exists_entireL_quadTwist_ne_zero y hβ ha H

/-! Part 6. The inputs of the reduction of the prime bound to (⋆), and the family used by `star_from_squeeze`,
statements as printed in the paper. -/

/-- D1. Data exist at every large scale x, with log b = x^ε and log x₁ = x^(ε/6). -/
example (P : Parameters) {ε : ℝ} (e0 : 0 < ε / 6) (e1 : ε < 1 / 100) : ∀ᶠ x in atTop, ∃ D : Data P,
    D.x = x ∧ log D.x₁ = x ^ (ε / 6) ∧ (1e6 * log x) ^ 2 ≤ log D.x₁ ∧
    log (log D.b) = ε * log x ∧ towerDeg D.s / log D.b ≤ #D.thick := exists_data P e0 e1

/-- D2. The remainder of the data in terms of the prime remainders at the two scales. -/
example {P} {D : Data P} : D.remainder = D.a * (#D.thick *
    (primeError P.d P.N₀ D.x - primeError P.d P.N₀ D.x₁) + #D.tops * primeError P.d 1 D.x₁) :=
  D.remainder_eq

/-- D3. A good second scale in every long window, uniformly in the weight X ∈ [0, e^t]. -/
example {E r E' r'} (h : IsPolar E r) (h' : IsPolar E' r') : ∀ᶠ t in atTop, ∀ X ∈ Set.Icc 0 t.exp,
    ∃ u ∈ Set.Icc t (t ^ 2), E u - X * E' u ≤ (-t).exp := h.exists_window_sub_mul_le h'

/-- F. The family given by Theorems A and B together: the first input of `star_from_squeeze`. -/
example {P} (D : Data P) : ∃ n, ∃ y : Fin n → _, LinearIndependent ℂ y ∧
    (1 - 4 / D.b ^ 2) * D.rowDim ≤ n ∧
    (∃ δ ≤ 5 * D.rowDim * log (1 + D.b ^ 2) * D.budget, D.IndexLe y δ) ∧ ∀ σ,
    LevelPlaces.LevelForm.covolumeSq (D.Θ 1 ∘ y) σ ≤ exp (n * (D.mainHeight - D.m * D.remainder + D.logB * D.budget)) :=
  D.exists_family_covolumeSq_le

/-- Crude bound used by `star_from_squeeze`. -/
example {P} {D : Data P} : |D.mainHeight| + D.m * |D.remainder| ≤ D.b ^ 2 * D.x ^ 99 :=
  D.abs_mainHeight_add_remainder_le

/-- Definition of the remainder R_{d,M}(x), unfolded to sums and logarithmic derivatives. -/
example (d M : ℕ) [Fact d.Prime] [NeZero M] (x : ℝ) : primeError d M x =
    (∑ k ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod M) k * (1 - chiK d k) / k * k ^ 0) / x ^ 0
    - (∑ k ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod M) k * (1 - chiK d k) / k * k ^ 1) / x ^ 1
    - x.log / Nat.totient M
    - ((∑ ξ : DirichletCharacter ℂ M, (logDeriv (entireL (quadTwist ξ d)) 1 - logDeriv (entireL ξ) 1) - 1)
        / Nat.totient M).re := rfl

/-! Part 7. The arithmetic of the parameters N₀ and d (Section "Why these hypotheses"). -/

/-- d ≡ 7 mod 8 is derived from the parameters, not assumed. -/
example (P : Parameters) : P.d % 8 = 7 := PrimeSevenModEight.mod_eight

/-- Every prime dividing N₁ splits in K. -/
example (P : Parameters) {s p : ℕ} (hp : p.Prime) (h : p ∣ P.N₁ s) : chiK P.d p = 1 :=
  P.chiK_eq_one_of_dvd hp h

/-- Every prime that does not split in K is at least 13. -/
example (P : Parameters) {p : ℕ} (hp : p.Prime) : chiK P.d p ≠ 1 → 13 ≤ p :=
  P.thirteen_le_of_chiK_ne_one hp

/-- No power of d is −1 mod N₀. -/
example (P : Parameters) (n : ℕ) : (P.d : ZMod P.N₀) ^ n ≠ -1 := P.pow_d_ne_neg_one n

/-- The thick places have class −1 mod 3^c N₀. -/
example {P} (D : Data P) {m : ℕ} (d : m ∣ P.N₁ D.s) (h : m ∣ P.N₀ * 3 ^ (Nat.log 3 D.s + 5)) :
    ∀ σ ∈ D.thick, P.placeClass d σ = -1 := D.thick_eq_neg_one_mod d h

/-- The number of tops is `towerDeg s` = 3^c · 2^s, the count that (D1) uses. -/
example {P} (D : Data P) : #D.tops = towerDeg D.s := by apply card_placeClass_eq

#print axioms star_from_squeeze
#print axioms grh_from_bound
