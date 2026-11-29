import OMAStatements.S_mo_515594

/-!
# Total positivity of Hadamard powers of the Pascal matrix (MO 515594)

We prove all four parts of `OMA.S_mo_515594.main`:
1. Strict positivity fails for some separated 3x3 minor at a positive exponent `r = 1/10`.
2. Specifically, `minor ![3, 4, 5] ![0, 1, 2] (1/10) < 0` and `minor ![3, 4, 5] ![0, 1, 2] 1 = 1 > 0`,
   yielding a root in `(1/10, 1)` by the Intermediate Value Theorem.
3. For every separated 3x3 minor and every exponent `r ≥ 1`, `minor a b r > 0`: after factoring
   out positive row/column weights, positivity reduces to
   `((p^r - 1) / (1 - q^(-r))) * ((v^r - 1) / (1 - u^(-r))) > 1`,
   where each factor is strictly increasing on `(0, ∞)` and the `r = 1` base case follows from
   Cauchy's Mean Value Theorem applied to falling-factorial polynomials.
4. For every separated k x k minor, strict log-supermodularity of binomial coefficients implies
   that the identity permutation strictly dominates every other permutation, so dividing by the
   diagonal product raised to `r` yields limit `1` as `r → ∞`.
-/

namespace OMA.P515594

open OMA.S_mo_515594
open scoped BigOperators

/-! ### Part 1 & Part 2: Explicit counterexample at `r = 1/10` and zero in `(1/10, 1)` -/

lemma minor_345_eq (r : ℝ) :
    minor ![3, 4, 5] ![0, 1, 2] r =
      (4 ^ r - 3 ^ r) * (10 ^ r - 3 ^ r) - (5 ^ r - 3 ^ r) * (6 ^ r - 3 ^ r) := by
  unfold minor
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h1 : (Nat.choose 3 0 : ℝ) = 1 := by exact_mod_cast (by decide : Nat.choose 3 0 = 1)
  have h2 : (Nat.choose 3 1 : ℝ) = 3 := by exact_mod_cast (by decide : Nat.choose 3 1 = 3)
  have h3 : (Nat.choose 3 2 : ℝ) = 3 := by exact_mod_cast (by decide : Nat.choose 3 2 = 3)
  have h4 : (Nat.choose 4 0 : ℝ) = 1 := by exact_mod_cast (by decide : Nat.choose 4 0 = 1)
  have h5 : (Nat.choose 4 1 : ℝ) = 4 := by exact_mod_cast (by decide : Nat.choose 4 1 = 4)
  have h6 : (Nat.choose 4 2 : ℝ) = 6 := by exact_mod_cast (by decide : Nat.choose 4 2 = 6)
  have h7 : (Nat.choose 5 0 : ℝ) = 1 := by exact_mod_cast (by decide : Nat.choose 5 0 = 1)
  have h8 : (Nat.choose 5 1 : ℝ) = 5 := by exact_mod_cast (by decide : Nat.choose 5 1 = 5)
  have h9 : (Nat.choose 5 2 : ℝ) = 10 := by exact_mod_cast (by decide : Nat.choose 5 2 = 10)
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, Real.one_rpow]
  ring

lemma rpow_inv10_lt {x c : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (h : c < x ^ (10 : ℕ)) :
    c ^ ((1 : ℝ) / 10) < x := by
  have h1 : c ^ ((1 : ℝ) / 10) < (x ^ (10 : ℕ)) ^ ((1 : ℝ) / 10) :=
    Real.rpow_lt_rpow hc h (by norm_num)
  rw [← Real.rpow_natCast x 10, ← Real.rpow_mul hx] at h1
  simpa using h1

lemma lt_rpow_inv10 {x c : ℝ} (hx : 0 ≤ x) (h : x ^ (10 : ℕ) < c) :
    x < c ^ ((1 : ℝ) / 10) := by
  have h1 : (x ^ (10 : ℕ)) ^ ((1 : ℝ) / 10) < c ^ ((1 : ℝ) / 10) :=
    Real.rpow_lt_rpow (pow_nonneg hx 10) h (by norm_num)
  rw [← Real.rpow_natCast x 10, ← Real.rpow_mul hx] at h1
  simpa using h1

lemma minor_345_inv10_neg : minor ![3, 4, 5] ![0, 1, 2] ((1 : ℝ) / 10) < 0 := by
  rw [minor_345_eq]
  have h3lo : (11161 : ℝ) / 10000 < (3 : ℝ) ^ ((1 : ℝ) / 10) :=
    lt_rpow_inv10 (by norm_num) (by norm_num)
  have h3hi : (3 : ℝ) ^ ((1 : ℝ) / 10) < (11162 : ℝ) / 10000 :=
    rpow_inv10_lt (by norm_num) (by norm_num) (by norm_num)
  have h4hi : (4 : ℝ) ^ ((1 : ℝ) / 10) < (11487 : ℝ) / 10000 :=
    rpow_inv10_lt (by norm_num) (by norm_num) (by norm_num)
  have h5lo : (11746 : ℝ) / 10000 < (5 : ℝ) ^ ((1 : ℝ) / 10) :=
    lt_rpow_inv10 (by norm_num) (by norm_num)
  have h6lo : (11962 : ℝ) / 10000 < (6 : ℝ) ^ ((1 : ℝ) / 10) :=
    lt_rpow_inv10 (by norm_num) (by norm_num)
  have h10hi : (10 : ℝ) ^ ((1 : ℝ) / 10) < (12590 : ℝ) / 10000 :=
    rpow_inv10_lt (by norm_num) (by norm_num) (by norm_num)
  have h43 : (3 : ℝ) ^ ((1 : ℝ) / 10) < (4 : ℝ) ^ ((1 : ℝ) / 10) :=
    Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  have h103 : (3 : ℝ) ^ ((1 : ℝ) / 10) < (10 : ℝ) ^ ((1 : ℝ) / 10) :=
    Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  nlinarith

lemma minor_345_one_pos : 0 < minor ![3, 4, 5] ![0, 1, 2] 1 := by
  rw [minor_345_eq]
  norm_num

lemma continuous_minor_345 : Continuous (fun r : ℝ => minor ![3, 4, 5] ![0, 1, 2] r) := by
  have heq : (fun r : ℝ => minor ![3, 4, 5] ![0, 1, 2] r) =
      fun r : ℝ => (4 ^ r - 3 ^ r) * (10 ^ r - 3 ^ r) - (5 ^ r - 3 ^ r) * (6 ^ r - 3 ^ r) :=
    funext minor_345_eq
  rw [heq]
  have h3 : Continuous (fun r : ℝ => (3 : ℝ) ^ r) :=
    continuous_const.rpow continuous_id (fun _ => Or.inl (by norm_num))
  have h4 : Continuous (fun r : ℝ => (4 : ℝ) ^ r) :=
    continuous_const.rpow continuous_id (fun _ => Or.inl (by norm_num))
  have h5 : Continuous (fun r : ℝ => (5 : ℝ) ^ r) :=
    continuous_const.rpow continuous_id (fun _ => Or.inl (by norm_num))
  have h6 : Continuous (fun r : ℝ => (6 : ℝ) ^ r) :=
    continuous_const.rpow continuous_id (fun _ => Or.inl (by norm_num))
  have h10 : Continuous (fun r : ℝ => (10 : ℝ) ^ r) :=
    continuous_const.rpow continuous_id (fun _ => Or.inl (by norm_num))
  exact ((h4.sub h3).mul (h10.sub h3)).sub ((h5.sub h3).mul (h6.sub h3))

lemma part2 :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ minor ![3, 4, 5] ![0, 1, 2] r < 0 ∧
      ∃ s ∈ Set.Ioo r 1, minor ![3, 4, 5] ![0, 1, 2] s = 0 := by
  refine ⟨(1 : ℝ) / 10, by norm_num, by norm_num, minor_345_inv10_neg, ?_⟩
  have hcont : ContinuousOn (fun r : ℝ => minor ![3, 4, 5] ![0, 1, 2] r) (Set.Icc ((1 : ℝ) / 10) 1) :=
    continuous_minor_345.continuousOn
  have hmem : (0 : ℝ) ∈ Set.Ioo (minor ![3, 4, 5] ![0, 1, 2] ((1 : ℝ) / 10)) (minor ![3, 4, 5] ![0, 1, 2] 1) :=
    ⟨minor_345_inv10_neg, minor_345_one_pos⟩
  exact intermediate_value_Ioo (by norm_num) hcont hmem

lemma part1 :
    ¬ ∀ (k : ℕ) (a b : Fin k → ℕ), StrictMono a → StrictMono b →
      (∀ i j, b j < a i) → ∀ r : ℝ, 0 < r → 0 < minor a b r := by
  intro hall
  have ha : StrictMono (![3, 4, 5] : Fin 3 → ℕ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hb : StrictMono (![0, 1, 2] : Fin 3 → ℕ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hab : ∀ i j : Fin 3, (![0, 1, 2] : Fin 3 → ℕ) j < (![3, 4, 5] : Fin 3 → ℕ) i := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  have hpos := hall 3 ![3, 4, 5] ![0, 1, 2] ha hb hab ((1 : ℝ) / 10) (by norm_num)
  linarith [minor_345_inv10_neg]

/-! ### Part 3: Every separated 3x3 minor is strictly positive for `r ≥ 1` -/

lemma my_descFactorial_add (a m n : ℕ) :
    a.descFactorial (m + n) = a.descFactorial m * (a - m).descFactorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.descFactorial_succ, Nat.descFactorial_succ, ih]
    have hsub : a - (m + n) = a - m - n := by omega
    rw [hsub]
    ring

noncomputable def descProd (c d : ℕ) (ξ : ℝ) : ℝ :=
  ∏ k ∈ Finset.range d, (ξ - ((c + k : ℕ) : ℝ))

lemma descProd_nat (c d a : ℕ) (h : c + d ≤ a) :
    descProd c d (a : ℝ) = ((a - c).descFactorial d : ℝ) := by
  induction d with
  | zero => simp [descProd]
  | succ d ih =>
    unfold descProd at ih ⊢
    rw [Finset.prod_range_succ, Nat.descFactorial_succ, Nat.cast_mul, mul_comm]
    rw [ih (by omega)]
    congr 1
    have hle : c + d ≤ a := by omega
    have h1 : a - c - d = a - (c + d) := by omega
    rw [h1, Nat.cast_sub hle]

lemma descProd_pos {c d : ℕ} {ξ : ℝ} (hξ : ((c + d : ℕ) : ℝ) < ξ) : 0 < descProd c d ξ := by
  unfold descProd
  apply Finset.prod_pos
  intro k hk
  rw [Finset.mem_range] at hk
  have : ((c + k : ℕ) : ℝ) < ((c + d : ℕ) : ℝ) := by exact_mod_cast (show c + k < c + d by omega)
  linarith

lemma descProd_strictMono {c d : ℕ} (hd : 0 < d) {ξ₁ ξ₂ : ℝ}
    (h1 : ((c + d : ℕ) : ℝ) < ξ₁) (h12 : ξ₁ < ξ₂) :
    descProd c d ξ₁ < descProd c d ξ₂ := by
  unfold descProd
  apply Finset.prod_lt_prod_of_nonempty
  · intro k hk
    rw [Finset.mem_range] at hk
    have : ((c + k : ℕ) : ℝ) < ((c + d : ℕ) : ℝ) := by exact_mod_cast (show c + k < c + d by omega)
    linarith
  · intro k _
    linarith
  · exact ⟨0, Finset.mem_range.mpr hd⟩

lemma choose_ratio_eq_descProd {b₀ b₁ a : ℕ} (hb : b₀ ≤ b₁) (ha : b₁ ≤ a) :
    ((a.choose b₁ : ℝ) / (a.choose b₀ : ℝ)) =
      ((b₀.factorial : ℝ) / (b₁.factorial : ℝ)) * descProd b₀ (b₁ - b₀) (a : ℝ) := by
  have hdesc : a.descFactorial b₁ = a.descFactorial b₀ * (a - b₀).descFactorial (b₁ - b₀) := by
    have hadd : b₀ + (b₁ - b₀) = b₁ := by omega
    conv_lhs => rw [← hadd]
    exact my_descFactorial_add a b₀ (b₁ - b₀)
  have h1 : (a.descFactorial b₁ : ℝ) = (b₁.factorial : ℝ) * (a.choose b₁ : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose a b₁
  have h0 : (a.descFactorial b₀ : ℝ) = (b₀.factorial : ℝ) * (a.choose b₀ : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose a b₀
  have hprod : descProd b₀ (b₁ - b₀) (a : ℝ) = ((a - b₀).descFactorial (b₁ - b₀) : ℝ) :=
    descProd_nat b₀ (b₁ - b₀) a (by omega)
  have hc0 : (a.choose b₀ : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : b₀ ≤ a)).ne'
  have hf1 : (b₁.factorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos b₁).ne'
  rw [hprod]
  have hmul : (b₁.factorial : ℝ) * (a.choose b₁ : ℝ) =
      (b₀.factorial : ℝ) * (a.choose b₀ : ℝ) * ((a - b₀).descFactorial (b₁ - b₀) : ℝ) := by
    rw [← h1, ← h0]
    exact_mod_cast hdesc
  field_simp [hc0, hf1]
  linarith

noncomputable def descProdDeriv (c d : ℕ) (ξ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range d, ∏ j ∈ (Finset.range d).erase k, (ξ - ((c + j : ℕ) : ℝ))

lemma hasDerivAt_descProd (c d : ℕ) (ξ : ℝ) :
    HasDerivAt (descProd c d) (descProdDeriv c d ξ) ξ := by
  have h := HasDerivAt.finsetProd (u := Finset.range d)
    (f := fun k (t : ℝ) => t - ((c + k : ℕ) : ℝ))
    (f' := fun _ => (1 : ℝ)) (x := ξ)
    (fun k _ => (hasDerivAt_id ξ).sub_const ((c + k : ℕ) : ℝ))
  have hfun : (∏ k ∈ Finset.range d, fun t : ℝ => t - ((c + k : ℕ) : ℝ)) = descProd c d := by
    ext t
    simp [descProd]
  have hval : (∑ i ∈ Finset.range d, (∏ j ∈ (Finset.range d).erase i, (ξ - ((c + j : ℕ) : ℝ))) • (1 : ℝ)) =
      descProdDeriv c d ξ := by
    simp [descProdDeriv]
  rw [hfun, hval] at h
  exact h

lemma descProdDeriv_pos {c d : ℕ} (hd : 0 < d) {ξ : ℝ} (hξ : ((c + d : ℕ) : ℝ) < ξ) :
    0 < descProdDeriv c d ξ := by
  unfold descProdDeriv
  apply Finset.sum_pos
  · intro k _
    apply Finset.prod_pos
    intro j hj
    have hjr := (Finset.mem_erase.mp hj).2
    rw [Finset.mem_range] at hjr
    have : ((c + j : ℕ) : ℝ) < ((c + d : ℕ) : ℝ) := by exact_mod_cast (show c + j < c + d by omega)
    linarith
  · exact ⟨0, Finset.mem_range.mpr hd⟩

lemma descProdDeriv_mono {c d : ℕ} {ξ₁ ξ₂ : ℝ}
    (h1 : ((c + d : ℕ) : ℝ) < ξ₁) (h12 : ξ₁ ≤ ξ₂) :
    descProdDeriv c d ξ₁ ≤ descProdDeriv c d ξ₂ := by
  unfold descProdDeriv
  apply Finset.sum_le_sum
  intro k _
  apply Finset.prod_le_prod
  · intro j hj
    have hjr := (Finset.mem_erase.mp hj).2
    rw [Finset.mem_range] at hjr
    have : ((c + j : ℕ) : ℝ) < ((c + d : ℕ) : ℝ) := by exact_mod_cast (show c + j < c + d by omega)
    linarith
  · intro j _
    linarith

lemma descProdDeriv_div_descProd {c d : ℕ} {ξ : ℝ} (hξ : ((c + d : ℕ) : ℝ) < ξ) :
    descProdDeriv c d ξ / descProd c d ξ =
      ∑ k ∈ Finset.range d, (1 : ℝ) / (ξ - ((c + k : ℕ) : ℝ)) := by
  have hne : descProd c d ξ ≠ 0 := (descProd_pos hξ).ne'
  unfold descProdDeriv
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hkr := Finset.mem_range.mp hk
  have hfk : 0 < ξ - ((c + k : ℕ) : ℝ) := by
    have : ((c + k : ℕ) : ℝ) < ((c + d : ℕ) : ℝ) := by exact_mod_cast (show c + k < c + d by omega)
    linarith
  have hsplit : descProd c d ξ = (ξ - ((c + k : ℕ) : ℝ)) *
      ∏ j ∈ (Finset.range d).erase k, (ξ - ((c + j : ℕ) : ℝ)) := by
    unfold descProd
    exact (Finset.mul_prod_erase (Finset.range d) (fun j => ξ - ((c + j : ℕ) : ℝ)) hk).symm
  have hprod_ne : ∏ j ∈ (Finset.range d).erase k, (ξ - ((c + j : ℕ) : ℝ)) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hsplit
    exact hne hsplit
  rw [hsplit]
  field_simp [hfk.ne', hprod_ne]

lemma descProd_div_deriv_strictMono {c d : ℕ} (hd : 0 < d) {ξ₁ ξ₂ : ℝ}
    (h1 : ((c + d : ℕ) : ℝ) < ξ₁) (h12 : ξ₁ < ξ₂) :
    descProd c d ξ₁ / descProdDeriv c d ξ₁ < descProd c d ξ₂ / descProdDeriv c d ξ₂ := by
  have h2 : ((c + d : ℕ) : ℝ) < ξ₂ := lt_trans h1 h12
  have hlog : descProdDeriv c d ξ₂ / descProd c d ξ₂ < descProdDeriv c d ξ₁ / descProd c d ξ₁ := by
    rw [descProdDeriv_div_descProd h1, descProdDeriv_div_descProd h2]
    apply Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hd⟩
    intro k hk
    have hkr := Finset.mem_range.mp hk
    have hfk1 : 0 < ξ₁ - ((c + k : ℕ) : ℝ) := by
      have : ((c + k : ℕ) : ℝ) < ((c + d : ℕ) : ℝ) := by exact_mod_cast (show c + k < c + d by omega)
      linarith
    exact one_div_lt_one_div_of_lt hfk1 (by linarith)
  have hp1 := descProd_pos h1
  have hp2 := descProd_pos h2
  have hd1 := descProdDeriv_pos hd h1
  have hd2 := descProdDeriv_pos hd h2
  rw [div_lt_div_iff₀ hd1 hd2]
  rw [div_lt_div_iff₀ hp2 hp1] at hlog
  linarith

lemma slope_strictMono_descProd {b₀ b₁ b₂ : ℕ} (hb01 : b₀ < b₁) (hb12 : b₁ < b₂)
    {a₀ a₁ a₂ : ℝ} (ha0 : (b₂ : ℝ) < a₀) (ha01 : a₀ < a₁) (ha12 : a₁ < a₂) :
    let x := descProd b₀ (b₁ - b₀)
    let y := descProd b₁ (b₂ - b₁)
    (x a₁ * y a₁ - x a₀ * y a₀) / (x a₁ - x a₀) <
      (x a₂ * y a₂ - x a₁ * y a₁) / (x a₂ - x a₁) := by
  intro x y
  have hd1 : 0 < b₁ - b₀ := by omega
  have hd2 : 0 < b₂ - b₁ := by omega
  have hcb1 : ((b₀ + (b₁ - b₀) : ℕ) : ℝ) < a₀ := by
    have : b₀ + (b₁ - b₀) = b₁ := by omega
    rw [this]
    have : (b₁ : ℝ) < (b₂ : ℝ) := by exact_mod_cast hb12
    linarith
  have hcb2 : ((b₁ + (b₂ - b₁) : ℕ) : ℝ) < a₀ := by
    have : b₁ + (b₂ - b₁) = b₂ := by omega
    rw [this]; exact ha0
  have hxd : ∀ ξ, HasDerivAt x (descProdDeriv b₀ (b₁ - b₀) ξ) ξ :=
    fun ξ => hasDerivAt_descProd b₀ (b₁ - b₀) ξ
  have hyd : ∀ ξ, HasDerivAt y (descProdDeriv b₁ (b₂ - b₁) ξ) ξ :=
    fun ξ => hasDerivAt_descProd b₁ (b₂ - b₁) ξ
  have hxyd : ∀ ξ, HasDerivAt (fun t => x t * y t)
      (descProdDeriv b₀ (b₁ - b₀) ξ * y ξ + x ξ * descProdDeriv b₁ (b₂ - b₁) ξ) ξ :=
    fun ξ => (hxd ξ).mul (hyd ξ)
  have hcont_x1 : ContinuousOn x (Set.Icc a₀ a₁) :=
    fun t _ => (hxd t).continuousAt.continuousWithinAt
  have hcont_xy1 : ContinuousOn (fun t => x t * y t) (Set.Icc a₀ a₁) :=
    fun t _ => (hxyd t).continuousAt.continuousWithinAt
  have hcmv1 := exists_ratio_hasDerivAt_eq_ratio_slope x (fun t => descProdDeriv b₀ (b₁ - b₀) t)
    ha01 hcont_x1 (fun t _ => hxd t) (fun t => x t * y t)
    (fun t => descProdDeriv b₀ (b₁ - b₀) t * y t + x t * descProdDeriv b₁ (b₂ - b₁) t)
    hcont_xy1 (fun t _ => hxyd t)
  rcases hcmv1 with ⟨ξ₁, ⟨hξ1l, hξ1r⟩, hrat1⟩
  have hcont_x2 : ContinuousOn x (Set.Icc a₁ a₂) :=
    fun t _ => (hxd t).continuousAt.continuousWithinAt
  have hcont_xy2 : ContinuousOn (fun t => x t * y t) (Set.Icc a₁ a₂) :=
    fun t _ => (hxyd t).continuousAt.continuousWithinAt
  have hcmv2 := exists_ratio_hasDerivAt_eq_ratio_slope x (fun t => descProdDeriv b₀ (b₁ - b₀) t)
    ha12 hcont_x2 (fun t _ => hxd t) (fun t => x t * y t)
    (fun t => descProdDeriv b₀ (b₁ - b₀) t * y t + x t * descProdDeriv b₁ (b₂ - b₁) t)
    hcont_xy2 (fun t _ => hxyd t)
  rcases hcmv2 with ⟨ξ₂, ⟨hξ2l, hξ2r⟩, hrat2⟩
  have hx01 : 0 < x a₁ - x a₀ := sub_pos.mpr (descProd_strictMono hd1 hcb1 ha01)
  have hx12 : 0 < x a₂ - x a₁ := sub_pos.mpr (descProd_strictMono hd1 (lt_trans hcb1 ha01) ha12)
  have hξ12 : ξ₁ < ξ₂ := lt_trans hξ1r hξ2l
  have hξ1_b1 : ((b₀ + (b₁ - b₀) : ℕ) : ℝ) < ξ₁ := lt_trans hcb1 hξ1l
  have hξ1_b2 : ((b₁ + (b₂ - b₁) : ℕ) : ℝ) < ξ₁ := lt_trans hcb2 hξ1l
  have hξ2_b1 : ((b₀ + (b₁ - b₀) : ℕ) : ℝ) < ξ₂ := lt_trans hξ1_b1 hξ12
  have hdx1 : 0 < descProdDeriv b₀ (b₁ - b₀) ξ₁ := descProdDeriv_pos hd1 hξ1_b1
  have hdx2 : 0 < descProdDeriv b₀ (b₁ - b₀) ξ₂ := descProdDeriv_pos hd1 hξ2_b1
  have hslope1 : (x a₁ * y a₁ - x a₀ * y a₀) / (x a₁ - x a₀) =
      y ξ₁ + (x ξ₁ / descProdDeriv b₀ (b₁ - b₀) ξ₁) * descProdDeriv b₁ (b₂ - b₁) ξ₁ := by
    have hmul : (x a₁ * y a₁ - x a₀ * y a₀) * descProdDeriv b₀ (b₁ - b₀) ξ₁ =
        (descProdDeriv b₀ (b₁ - b₀) ξ₁ * y ξ₁ + x ξ₁ * descProdDeriv b₁ (b₂ - b₁) ξ₁) * (x a₁ - x a₀) := by
      linarith
    field_simp [hx01.ne', hdx1.ne']
    linarith
  have hslope2 : (x a₂ * y a₂ - x a₁ * y a₁) / (x a₂ - x a₁) =
      y ξ₂ + (x ξ₂ / descProdDeriv b₀ (b₁ - b₀) ξ₂) * descProdDeriv b₁ (b₂ - b₁) ξ₂ := by
    have hmul : (x a₂ * y a₂ - x a₁ * y a₁) * descProdDeriv b₀ (b₁ - b₀) ξ₂ =
        (descProdDeriv b₀ (b₁ - b₀) ξ₂ * y ξ₂ + x ξ₂ * descProdDeriv b₁ (b₂ - b₁) ξ₂) * (x a₂ - x a₁) := by
      linarith
    field_simp [hx12.ne', hdx2.ne']
    linarith
  rw [hslope1, hslope2]
  have hy_lt : y ξ₁ < y ξ₂ := descProd_strictMono hd2 hξ1_b2 hξ12
  have hr_lt : x ξ₁ / descProdDeriv b₀ (b₁ - b₀) ξ₁ < x ξ₂ / descProdDeriv b₀ (b₁ - b₀) ξ₂ :=
    descProd_div_deriv_strictMono hd1 hξ1_b1 hξ12
  have hr_pos : 0 < x ξ₁ / descProdDeriv b₀ (b₁ - b₀) ξ₁ :=
    div_pos (descProd_pos hξ1_b1) hdx1
  have hdy1_pos : 0 < descProdDeriv b₁ (b₂ - b₁) ξ₁ := descProdDeriv_pos hd2 hξ1_b2
  have hdy_le : descProdDeriv b₁ (b₂ - b₁) ξ₁ ≤ descProdDeriv b₁ (b₂ - b₁) ξ₂ :=
    descProdDeriv_mono hξ1_b2 hξ12.le
  have hterm : (x ξ₁ / descProdDeriv b₀ (b₁ - b₀) ξ₁) * descProdDeriv b₁ (b₂ - b₁) ξ₁ ≤
      (x ξ₂ / descProdDeriv b₀ (b₁ - b₀) ξ₂) * descProdDeriv b₁ (b₂ - b₁) ξ₂ :=
    mul_le_mul hr_lt.le hdy_le hdy1_pos.le (le_trans hr_pos.le hr_lt.le)
  linarith

lemma rpow_ratio_mono {p q : ℝ} (hp : 1 < p) (hq : 1 < q) {r : ℝ} (hr : 1 ≤ r) :
    (p - 1) / (1 - q⁻¹) ≤ (p ^ r - 1) / (1 - q ^ (-r)) := by
  let A := Real.log p
  let B := Real.log q
  have hA : 0 < A := Real.log_pos hp
  have hB : 0 < B := Real.log_pos hq
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  let f : ℝ → ℝ := fun t => (Real.exp (A * t) - 1) / (1 - Real.exp (-(B * t)))
  have hf_eq : ∀ t : ℝ, f t = (p ^ t - 1) / (1 - q ^ (-t)) := by
    intro t
    simp only [f, A, B]
    rw [Real.rpow_def_of_pos hp0, Real.rpow_def_of_pos hq0]
    ring_nf
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < deriv f t := by
    intro t ht
    have ht0 : 0 < t := ht
    have hnum_d : HasDerivAt (fun s => Real.exp (A * s) - 1) (Real.exp (A * t) * A) t := by
      have h0 : HasDerivAt (fun s => A * s) A t := by
        simpa using (hasDerivAt_id t).const_mul A
      simpa using h0.exp.sub_const 1
    have hden_d : HasDerivAt (fun s => 1 - Real.exp (-(B * s))) (Real.exp (-(B * t)) * B) t := by
      have h0 : HasDerivAt (fun s => (-B) * s) (-B) t := by
        simpa using (hasDerivAt_id t).const_mul (-B)
      have h1 : HasDerivAt (fun s => -(B * s)) (-B) t := by
        have heq : (fun s => (-B) * s) = (fun s => -(B * s)) := by ext s; ring
        rwa [heq] at h0
      have h2 := h1.exp.const_sub 1
      have hval : -(Real.exp (-(B * t)) * -B) = Real.exp (-(B * t)) * B := by ring
      rwa [hval] at h2
    have hBt : 0 < B * t := mul_pos hB ht0
    have hAt : 0 < A * t := mul_pos hA ht0
    have hden_pos : 0 < 1 - Real.exp (-(B * t)) := by
      have : Real.exp (-(B * t)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have hfd : HasDerivAt f
        ((Real.exp (A * t) * A * (1 - Real.exp (-(B * t))) -
          (Real.exp (A * t) - 1) * (Real.exp (-(B * t)) * B)) /
          (1 - Real.exp (-(B * t))) ^ 2) t :=
      hnum_d.div hden_d hden_pos.ne'
    rw [hfd.deriv]
    apply div_pos _ (sq_pos_of_pos hden_pos)
    have h1 : 1 - Real.exp (-(A * t)) < A * t := by
      have := Real.add_one_lt_exp (neg_ne_zero.mpr hAt.ne')
      linarith
    have h2 : B * t < Real.exp (B * t) - 1 := by
      have := Real.add_one_lt_exp hBt.ne'
      linarith
    have h3 : (1 - Real.exp (-(A * t))) * (B * t) < (A * t) * (Real.exp (B * t) - 1) := by
      have hpos1 : 0 < 1 - Real.exp (-(A * t)) := by
        have : Real.exp (-(A * t)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        linarith
      nlinarith
    have heA : 0 < Real.exp (A * t) := Real.exp_pos _
    have heB : 0 < Real.exp (-(B * t)) := Real.exp_pos _
    have hmul : Real.exp (A * t) * Real.exp (-(B * t)) * ((1 - Real.exp (-(A * t))) * (B * t)) <
        Real.exp (A * t) * Real.exp (-(B * t)) * ((A * t) * (Real.exp (B * t) - 1)) :=
      mul_lt_mul_of_pos_left h3 (mul_pos heA heB)
    have hsimp1 : Real.exp (A * t) * (1 - Real.exp (-(A * t))) = Real.exp (A * t) - 1 := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsimp2 : Real.exp (-(B * t)) * (Real.exp (B * t) - 1) = 1 - Real.exp (-(B * t)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h4 : (Real.exp (A * t) - 1) * (Real.exp (-(B * t)) * B) * t <
        (Real.exp (A * t) * A) * (1 - Real.exp (-(B * t))) * t := by
      have hl : Real.exp (A * t) * Real.exp (-(B * t)) * ((1 - Real.exp (-(A * t))) * (B * t)) =
          (Real.exp (A * t) - 1) * (Real.exp (-(B * t)) * B) * t := by
        calc Real.exp (A * t) * Real.exp (-(B * t)) * ((1 - Real.exp (-(A * t))) * (B * t))
            = (Real.exp (A * t) * (1 - Real.exp (-(A * t)))) * (Real.exp (-(B * t)) * B) * t := by ring
          _ = (Real.exp (A * t) - 1) * (Real.exp (-(B * t)) * B) * t := by rw [hsimp1]
      have hr' : Real.exp (A * t) * Real.exp (-(B * t)) * ((A * t) * (Real.exp (B * t) - 1)) =
          (Real.exp (A * t) * A) * (1 - Real.exp (-(B * t))) * t := by
        calc Real.exp (A * t) * Real.exp (-(B * t)) * ((A * t) * (Real.exp (B * t) - 1))
            = (Real.exp (A * t) * A) * (Real.exp (-(B * t)) * (Real.exp (B * t) - 1)) * t := by ring
          _ = (Real.exp (A * t) * A) * (1 - Real.exp (-(B * t))) * t := by rw [hsimp2]
      linarith
    have h5 : (Real.exp (A * t) - 1) * (Real.exp (-(B * t)) * B) <
        (Real.exp (A * t) * A) * (1 - Real.exp (-(B * t))) := by
      nlinarith
    linarith
  have hcont : ContinuousOn f (Set.Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := ht
    have hden_pos : 0 < 1 - Real.exp (-(B * t)) := by
      have : Real.exp (-(B * t)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      linarith
    have hnum_c : ContinuousAt (fun s => Real.exp (A * s) - 1) t :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub continuous_const |>.continuousAt
    have hden_c : ContinuousAt (fun s => 1 - Real.exp (-(B * s))) t :=
      (continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).continuousAt
    exact (hnum_c.div hden_c hden_pos.ne').continuousWithinAt
  have hmono : StrictMonoOn f (Set.Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont (by simpa [interior_Ioi] using hderiv)
  have hr_mem : r ∈ Set.Ioi (0 : ℝ) := by
    show 0 < r
    linarith
  have hle : f 1 ≤ f r := hmono.monotoneOn (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) hr_mem hr
  rw [hf_eq 1, hf_eq r, Real.rpow_one, Real.rpow_neg_one] at hle
  exact hle

lemma det_3x3_factor {c0 c1 c2 x0 y0 p q u v r : ℝ}
    (hc0 : 0 < c0) (hc1 : 0 < c1) (hc2 : 0 < c2) (hx0 : 0 < x0) (hy0 : 0 < y0)
    (hp : 0 < p) (hq : 0 < q) (hu : 0 < u) (hv : 0 < v) :
    (Matrix.of ![![c0 ^ r, (c0 * x0) ^ r, (c0 * (x0 * y0)) ^ r],
                 ![c1 ^ r, (c1 * (x0 * p)) ^ r, (c1 * (x0 * p * (y0 * u))) ^ r],
                 ![c2 ^ r, (c2 * (x0 * p * q)) ^ r, (c2 * (x0 * p * q * (y0 * u * v))) ^ r]]).det =
      c0 ^ r * c1 ^ r * c2 ^ r * x0 ^ r * (x0 * y0) ^ r * p ^ r *
        ((p ^ r - 1) * q ^ r * u ^ r * (v ^ r - 1) - (q ^ r - 1) * (u ^ r - 1)) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [Real.mul_rpow hc0.le hx0.le,
      Real.mul_rpow hc0.le (mul_pos hx0 hy0).le,
      Real.mul_rpow hc1.le (mul_pos hx0 hp).le,
      Real.mul_rpow hx0.le hp.le,
      Real.mul_rpow hc1.le (mul_pos (mul_pos hx0 hp) (mul_pos hy0 hu)).le,
      Real.mul_rpow (mul_pos hx0 hp).le (mul_pos hy0 hu).le,
      Real.mul_rpow hx0.le hp.le,
      Real.mul_rpow hy0.le hu.le,
      Real.mul_rpow hc2.le (mul_pos (mul_pos hx0 hp) hq).le,
      Real.mul_rpow (mul_pos hx0 hp).le hq.le,
      Real.mul_rpow hx0.le hp.le,
      Real.mul_rpow hc2.le (mul_pos (mul_pos (mul_pos hx0 hp) hq) (mul_pos (mul_pos hy0 hu) hv)).le,
      Real.mul_rpow (mul_pos (mul_pos hx0 hp) hq).le (mul_pos (mul_pos hy0 hu) hv).le,
      Real.mul_rpow (mul_pos hx0 hp).le hq.le,
      Real.mul_rpow hx0.le hp.le,
      Real.mul_rpow (mul_pos hy0 hu).le hv.le,
      Real.mul_rpow hy0.le hu.le,
      Real.mul_rpow hx0.le hy0.le]
  ring

lemma part3_core {p q u v r : ℝ} (hp : 1 < p) (hq : 1 < q) (hu : 1 < u) (hv : 1 < v)
    (hr : 1 ≤ r) (hbase : 1 < ((p - 1) / (1 - q⁻¹)) * ((v - 1) / (1 - u⁻¹))) :
    0 < (p ^ r - 1) * q ^ r * u ^ r * (v ^ r - 1) - (q ^ r - 1) * (u ^ r - 1) := by
  have hm1 := rpow_ratio_mono hp hq hr
  have hm2 := rpow_ratio_mono hv hu hr
  have hp_pos : 0 < (p - 1) / (1 - q⁻¹) := div_pos (by linarith) (sub_pos.mpr (inv_lt_one_of_one_lt₀ hq))
  have hv_pos : 0 < (v - 1) / (1 - u⁻¹) := div_pos (by linarith) (sub_pos.mpr (inv_lt_one_of_one_lt₀ hu))
  have hprod : 1 < ((p ^ r - 1) / (1 - q ^ (-r))) * ((v ^ r - 1) / (1 - u ^ (-r))) :=
    lt_of_lt_of_le hbase (mul_le_mul hm1 hm2 hv_pos.le (le_trans hp_pos.le hm1))
  have hr0 : 0 < r := by linarith
  have hqr_gt1 : 1 < q ^ r := Real.one_lt_rpow hq hr0
  have hur_gt1 : 1 < u ^ r := Real.one_lt_rpow hu hr0
  have hqr_pos : 0 < q ^ r := by linarith
  have hur_pos : 0 < u ^ r := by linarith
  have hqneg : 1 - q ^ (-r) = (q ^ r - 1) / q ^ r := by
    rw [Real.rpow_neg (by linarith)]
    field_simp [hqr_pos.ne']
  have huneg : 1 - u ^ (-r) = (u ^ r - 1) / u ^ r := by
    rw [Real.rpow_neg (by linarith)]
    field_simp [hur_pos.ne']
  rw [hqneg, huneg] at hprod
  have hden_pos : 0 < (q ^ r - 1) * (u ^ r - 1) := mul_pos (by linarith) (by linarith)
  have hrew : ((p ^ r - 1) / ((q ^ r - 1) / q ^ r)) * ((v ^ r - 1) / ((u ^ r - 1) / u ^ r)) =
      ((p ^ r - 1) * q ^ r * u ^ r * (v ^ r - 1)) / ((q ^ r - 1) * (u ^ r - 1)) := by
    field_simp [hqr_pos.ne', hur_pos.ne', (sub_pos.mpr hqr_gt1).ne', (sub_pos.mpr hur_gt1).ne']
  rw [hrew, one_lt_div hden_pos] at hprod
  linarith

lemma base_ratio_gt_one {X0 X1 X2 Y0 Y1 Y2 : ℝ}
    (hX0 : 0 < X0) (hX1 : 0 < X1) (hX2 : 0 < X2) (hY0 : 0 < Y0) (hY1 : 0 < Y1)
    (hX01 : X0 < X1) (hX12 : X1 < X2) (hY01 : Y0 < Y1)
    (hslope : (X1 * Y1 - X0 * Y0) / (X1 - X0) < (X2 * Y2 - X1 * Y1) / (X2 - X1)) :
    1 < (((X1 / X0) - 1) / (1 - (X2 / X1)⁻¹)) * (((Y2 / Y1) - 1) / (1 - (Y1 / Y0)⁻¹)) := by
  have hq : 1 < X2 / X1 := (one_lt_div hX1).mpr hX12
  have hu : 1 < Y1 / Y0 := (one_lt_div hY0).mpr hY01
  have hq_den : 0 < 1 - (X2 / X1)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)
  have hu_den : 0 < 1 - (Y1 / Y0)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hu)
  have hx01 : 0 < X1 - X0 := sub_pos.mpr hX01
  have hx12 : 0 < X2 - X1 := sub_pos.mpr hX12
  have hdiff : 0 < (X2 * Y2 - X1 * Y1) * (X1 - X0) - (X1 * Y1 - X0 * Y0) * (X2 - X1) := by
    rw [div_lt_div_iff₀ hx01 hx12] at hslope
    linarith
  have hid : (((X1 / X0) - 1) * ((Y2 / Y1) - 1) - (1 - (X2 / X1)⁻¹) * (1 - (Y1 / Y0)⁻¹)) *
      (X0 * X2 * Y1 * Y1) =
      ((X2 * Y2 - X1 * Y1) * (X1 - X0) - (X1 * Y1 - X0 * Y0) * (X2 - X1)) * Y1 := by
    field_simp [hX0.ne', hX1.ne', hX2.ne', hY0.ne', hY1.ne']
    ring
  have hscale : 0 < X0 * X2 * Y1 * Y1 := by positivity
  have hrhs : 0 < ((X2 * Y2 - X1 * Y1) * (X1 - X0) - (X1 * Y1 - X0 * Y0) * (X2 - X1)) * Y1 :=
    mul_pos hdiff hY1
  have hnum_pos : 0 < ((X1 / X0) - 1) * ((Y2 / Y1) - 1) - (1 - (X2 / X1)⁻¹) * (1 - (Y1 / Y0)⁻¹) := by
    nlinarith
  rw [div_mul_div_comm, one_lt_div (mul_pos hq_den hu_den)]
  linarith

lemma part3 :
    ∀ a b : Fin 3 → ℕ, StrictMono a → StrictMono b → (∀ i j, b j < a i) →
      ∀ r : ℝ, 1 ≤ r → 0 < minor a b r := by
  intro a b ha hb hab r hr
  have ha01 : a 0 < a 1 := ha (by decide : (0 : Fin 3) < 1)
  have ha12 : a 1 < a 2 := ha (by decide : (1 : Fin 3) < 2)
  have hb01 : b 0 < b 1 := hb (by decide : (0 : Fin 3) < 1)
  have hb12 : b 1 < b 2 := hb (by decide : (1 : Fin 3) < 2)
  have hb2a0 : b 2 < a 0 := hab 0 2
  set c0 : ℝ := ((a 0).choose (b 0) : ℝ)
  set c1 : ℝ := ((a 1).choose (b 0) : ℝ)
  set c2 : ℝ := ((a 2).choose (b 0) : ℝ)
  have hc0 : 0 < c0 := Nat.cast_pos.mpr (Nat.choose_pos (by omega : b 0 ≤ a 0))
  have hc1 : 0 < c1 := Nat.cast_pos.mpr (Nat.choose_pos (by omega : b 0 ≤ a 1))
  have hc2 : 0 < c2 := Nat.cast_pos.mpr (Nat.choose_pos (by omega : b 0 ≤ a 2))
  let Xf : ℝ → ℝ := descProd (b 0) (b 1 - b 0)
  let Yf : ℝ → ℝ := descProd (b 1) (b 2 - b 1)
  let F1 : ℝ := ((b 0).factorial : ℝ) / ((b 1).factorial : ℝ)
  let F2 : ℝ := ((b 1).factorial : ℝ) / ((b 2).factorial : ℝ)
  have hF1 : 0 < F1 := div_pos (Nat.cast_pos.mpr (Nat.factorial_pos (b 0)))
    (Nat.cast_pos.mpr (Nat.factorial_pos (b 1)))
  have hF2 : 0 < F2 := div_pos (Nat.cast_pos.mpr (Nat.factorial_pos (b 1)))
    (Nat.cast_pos.mpr (Nat.factorial_pos (b 2)))
  have ha0_b1 : ((b 0 + (b 1 - b 0) : ℕ) : ℝ) < (a 0 : ℝ) := by
    have : b 0 + (b 1 - b 0) < a 0 := by omega
    exact_mod_cast this
  have ha0_b2 : ((b 1 + (b 2 - b 1) : ℕ) : ℝ) < (a 0 : ℝ) := by
    have : b 1 + (b 2 - b 1) < a 0 := by omega
    exact_mod_cast this
  have ha01R : (a 0 : ℝ) < (a 1 : ℝ) := by exact_mod_cast ha01
  have ha12R : (a 1 : ℝ) < (a 2 : ℝ) := by exact_mod_cast ha12
  have hX0 : 0 < Xf (a 0 : ℝ) := descProd_pos ha0_b1
  have hX1 : 0 < Xf (a 1 : ℝ) := descProd_pos (lt_trans ha0_b1 ha01R)
  have hX2 : 0 < Xf (a 2 : ℝ) := descProd_pos (lt_trans (lt_trans ha0_b1 ha01R) ha12R)
  have hY0 : 0 < Yf (a 0 : ℝ) := descProd_pos ha0_b2
  have hY1 : 0 < Yf (a 1 : ℝ) := descProd_pos (lt_trans ha0_b2 ha01R)
  have hX01 : Xf (a 0 : ℝ) < Xf (a 1 : ℝ) := descProd_strictMono (by omega) ha0_b1 ha01R
  have hX12 : Xf (a 1 : ℝ) < Xf (a 2 : ℝ) := descProd_strictMono (by omega) (lt_trans ha0_b1 ha01R) ha12R
  have hY01 : Yf (a 0 : ℝ) < Yf (a 1 : ℝ) := descProd_strictMono (by omega) ha0_b2 ha01R
  have hY12 : Yf (a 1 : ℝ) < Yf (a 2 : ℝ) := descProd_strictMono (by omega) (lt_trans ha0_b2 ha01R) ha12R
  set x0 : ℝ := F1 * Xf (a 0 : ℝ)
  set y0 : ℝ := F2 * Yf (a 0 : ℝ)
  set p : ℝ := Xf (a 1 : ℝ) / Xf (a 0 : ℝ)
  set q : ℝ := Xf (a 2 : ℝ) / Xf (a 1 : ℝ)
  set u : ℝ := Yf (a 1 : ℝ) / Yf (a 0 : ℝ)
  set v : ℝ := Yf (a 2 : ℝ) / Yf (a 1 : ℝ)
  have hx0 : 0 < x0 := mul_pos hF1 hX0
  have hy0 : 0 < y0 := mul_pos hF2 hY0
  have hp : 1 < p := (one_lt_div hX0).mpr hX01
  have hq : 1 < q := (one_lt_div hX1).mpr hX12
  have hu : 1 < u := (one_lt_div hY0).mpr hY01
  have hv : 1 < v := (one_lt_div hY1).mpr hY12
  have hch1 : ∀ i : Fin 3, ((a i).choose (b 1) : ℝ) = ((a i).choose (b 0) : ℝ) * (F1 * Xf (a i : ℝ)) := by
    intro i
    have hi : b 1 ≤ a i := le_of_lt (hab i 1)
    have h0 : 0 < ((a i).choose (b 0) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (le_of_lt (hab i 0)))
    have hr1 := choose_ratio_eq_descProd (le_of_lt hb01) hi
    rw [div_eq_iff h0.ne'] at hr1
    linarith
  have hch2 : ∀ i : Fin 3, ((a i).choose (b 2) : ℝ) = ((a i).choose (b 1) : ℝ) * (F2 * Yf (a i : ℝ)) := by
    intro i
    have hi : b 2 ≤ a i := le_of_lt (hab i 2)
    have h1 : 0 < ((a i).choose (b 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (le_of_lt (hab i 1)))
    have hr2 := choose_ratio_eq_descProd (le_of_lt hb12) hi
    rw [div_eq_iff h1.ne'] at hr2
    linarith
  have hmat : Matrix.of (fun i j : Fin 3 => ((a i).choose (b j) : ℝ) ^ r) =
      Matrix.of ![![c0 ^ r, (c0 * x0) ^ r, (c0 * (x0 * y0)) ^ r],
                   ![c1 ^ r, (c1 * (x0 * p)) ^ r, (c1 * (x0 * p * (y0 * u))) ^ r],
                   ![c2 ^ r, (c2 * (x0 * p * q)) ^ r, (c2 * (x0 * p * q * (y0 * u * v))) ^ r]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
    · rfl
    · rw [hch1 0]
    · rw [hch2 0, hch1 0]; congr 1; ring
    · rfl
    · rw [hch1 1]; congr 1; simp only [c1, x0, p]; field_simp [hX0.ne']
    · rw [hch2 1, hch1 1]; congr 1; simp only [c1, x0, y0, p, u]; field_simp [hX0.ne', hY0.ne']
    · rfl
    · rw [hch1 2]; congr 1; simp only [c2, x0, p, q]; field_simp [hX0.ne', hX1.ne']
    · rw [hch2 2, hch1 2]; congr 1; simp only [c2, x0, y0, p, q, u, v]; field_simp [hX0.ne', hX1.ne', hY0.ne', hY1.ne']
  unfold minor
  rw [hmat, det_3x3_factor hc0 hc1 hc2 hx0 hy0 (by linarith) (by linarith) (by linarith) (by linarith)]
  have hpre : 0 < c0 ^ r * c1 ^ r * c2 ^ r * x0 ^ r * (x0 * y0) ^ r * p ^ r := by
    positivity
  have hslope := slope_strictMono_descProd hb01 hb12 (by exact_mod_cast hb2a0) ha01R ha12R
  have hbase : 1 < ((p - 1) / (1 - q⁻¹)) * ((v - 1) / (1 - u⁻¹)) :=
    base_ratio_gt_one hX0 hX1 hX2 hY0 hY1 hX01 hX12 hY01 hslope
  exact mul_pos hpre (part3_core hp hq hu hv hr hbase)

/-! ### Part 4: Every separated k x k minor is eventually strictly positive as `r → ∞` -/

lemma descFactorial_strictMono_left {d m₁ m₂ : ℕ} (hd : 0 < d) (hm : d ≤ m₁) (h12 : m₁ < m₂) :
    m₁.descFactorial d < m₂.descFactorial d := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    cases d with
    | zero => simpa using h12
    | succ d' =>
      have hsub : m₁ - (d' + 1) < m₂ - (d' + 1) := by omega
      have hpos : 0 < m₁.descFactorial (d' + 1) := Nat.descFactorial_pos.mpr (by omega)
      have hlt : m₁.descFactorial (d' + 1) < m₂.descFactorial (d' + 1) := ih (by omega) (by omega)
      have hpos2 : 0 < m₂ - (d' + 1) := by omega
      calc (m₁ - (d' + 1)) * m₁.descFactorial (d' + 1)
          < (m₂ - (d' + 1)) * m₁.descFactorial (d' + 1) := Nat.mul_lt_mul_of_pos_right hsub hpos
        _ < (m₂ - (d' + 1)) * m₂.descFactorial (d' + 1) := Nat.mul_lt_mul_of_pos_left hlt hpos2

lemma choose_log_supermod {a₁ a₂ b₁ b₂ : ℕ}
    (ha : a₁ < a₂) (hb : b₁ < b₂) (hba : b₂ ≤ a₁) :
    a₁.choose b₂ * a₂.choose b₁ < a₁.choose b₁ * a₂.choose b₂ := by
  apply Nat.lt_of_mul_lt_mul_left (a := b₁.factorial * b₂.factorial)
  have hL : b₁.factorial * b₂.factorial * (a₁.choose b₂ * a₂.choose b₁) =
      a₁.descFactorial b₂ * a₂.descFactorial b₁ := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    ring
  have hR : b₁.factorial * b₂.factorial * (a₁.choose b₁ * a₂.choose b₂) =
      a₁.descFactorial b₁ * a₂.descFactorial b₂ := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    ring
  rw [hL, hR]
  have hadd : b₁ + (b₂ - b₁) = b₂ := by omega
  have h1 : a₁.descFactorial b₂ = a₁.descFactorial b₁ * (a₁ - b₁).descFactorial (b₂ - b₁) := by
    conv_lhs => rw [← hadd]
    exact my_descFactorial_add a₁ b₁ (b₂ - b₁)
  have h2 : a₂.descFactorial b₂ = a₂.descFactorial b₁ * (a₂ - b₁).descFactorial (b₂ - b₁) := by
    conv_lhs => rw [← hadd]
    exact my_descFactorial_add a₂ b₁ (b₂ - b₁)
  rw [h1, h2]
  have hcommon : 0 < a₁.descFactorial b₁ * a₂.descFactorial b₁ :=
    Nat.mul_pos (Nat.descFactorial_pos.mpr (by omega)) (Nat.descFactorial_pos.mpr (by omega))
  have hlt : (a₁ - b₁).descFactorial (b₂ - b₁) < (a₂ - b₁).descFactorial (b₂ - b₁) :=
    descFactorial_strictMono_left (by omega) (by omega) (by omega)
  calc a₁.descFactorial b₁ * (a₁ - b₁).descFactorial (b₂ - b₁) * a₂.descFactorial b₁
      = (a₁.descFactorial b₁ * a₂.descFactorial b₁) * (a₁ - b₁).descFactorial (b₂ - b₁) := by ring
    _ < (a₁.descFactorial b₁ * a₂.descFactorial b₁) * (a₂ - b₁).descFactorial (b₂ - b₁) :=
        Nat.mul_lt_mul_of_pos_left hlt hcommon
    _ = a₁.descFactorial b₁ * (a₂.descFactorial b₁ * (a₂ - b₁).descFactorial (b₂ - b₁)) := by ring

lemma perm_prod_lt_diag {k : ℕ} {a b : Fin k → ℕ}
    (ha : StrictMono a) (hb : StrictMono b) (hab : ∀ i j, b j < a i) :
    ∀ σ : Equiv.Perm (Fin k), σ ≠ 1 →
      ∏ i : Fin k, (a i).choose (b (σ i)) < ∏ i : Fin k, (a i).choose (b i) := by
  suffices h : ∀ m : ℕ, ∀ σ : Equiv.Perm (Fin k),
      (Finset.univ.filter (fun i : Fin k => σ i ≠ i)).card = m →
      σ ≠ 1 → ∏ i : Fin k, (a i).choose (b (σ i)) < ∏ i : Fin k, (a i).choose (b i) by
    intro σ hne
    exact h _ σ rfl hne
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro σ hm hne
    let S := Finset.univ.filter (fun i : Fin k => σ i ≠ i)
    have hSne : S.Nonempty := by
      by_contra hE
      apply hne
      apply Equiv.ext
      intro i
      by_contra hi
      exact hE ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i₀ := S.min' hSne
    have hi₀S : i₀ ∈ S := Finset.min'_mem S hSne
    have hi₀_ne : σ i₀ ≠ i₀ := (Finset.mem_filter.mp hi₀S).2
    let j₀ := σ⁻¹ i₀
    have hj₀_eq : σ j₀ = i₀ := σ.apply_symm_apply i₀
    have hj₀_ne_i₀ : j₀ ≠ i₀ := by
      intro hEq
      rw [hEq] at hj₀_eq
      exact hi₀_ne hj₀_eq
    have hj₀S : j₀ ∈ S := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [hj₀_eq]; exact hj₀_ne_i₀.symm⟩
    have hi₀_lt_j₀ : i₀ < j₀ := lt_of_le_of_ne (Finset.min'_le S j₀ hj₀S) hj₀_ne_i₀.symm
    have hσi₀S : σ i₀ ∈ S := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hfix
      exact hi₀_ne (σ.injective hfix)
    have hi₀_lt_σi₀ : i₀ < σ i₀ := lt_of_le_of_ne (Finset.min'_le S (σ i₀) hσi₀S) hi₀_ne.symm
    let τ : Equiv.Perm (Fin k) := σ * Equiv.swap i₀ j₀
    have hτ_i₀ : τ i₀ = i₀ := by simp [τ, hj₀_eq]
    have hτ_j₀ : τ j₀ = σ i₀ := by simp [τ]
    have hτ_other : ∀ x : Fin k, x ≠ i₀ → x ≠ j₀ → τ x = σ x := by
      intro x hx1 hx2
      simp [τ, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
    let P : Finset (Fin k) := {i₀, j₀}
    have hstep : ∏ i : Fin k, (a i).choose (b (σ i)) < ∏ i : Fin k, (a i).choose (b (τ i)) := by
      have hsplit_σ : ∏ i : Fin k, (a i).choose (b (σ i)) =
          (∏ i ∈ P, (a i).choose (b (σ i))) * (∏ i ∈ Pᶜ, (a i).choose (b (σ i))) :=
        (Finset.prod_mul_prod_compl P _).symm
      have hsplit_τ : ∏ i : Fin k, (a i).choose (b (τ i)) =
          (∏ i ∈ P, (a i).choose (b (τ i))) * (∏ i ∈ Pᶜ, (a i).choose (b (τ i))) :=
        (Finset.prod_mul_prod_compl P _).symm
      rw [hsplit_σ, hsplit_τ]
      have hrest_eq : ∏ i ∈ Pᶜ, (a i).choose (b (σ i)) = ∏ i ∈ Pᶜ, (a i).choose (b (τ i)) := by
        apply Finset.prod_congr rfl
        intro x hx
        have hxn : x ∉ P := Finset.mem_compl.mp hx
        simp only [P, Finset.mem_insert, Finset.mem_singleton, not_or] at hxn
        rw [hτ_other x hxn.1 hxn.2]
      rw [hrest_eq]
      have hrest_pos : 0 < ∏ i ∈ Pᶜ, (a i).choose (b (τ i)) :=
        Finset.prod_pos fun i _ => Nat.choose_pos (le_of_lt (hab i (τ i)))
      apply Nat.mul_lt_mul_of_pos_right _ hrest_pos
      rw [Finset.prod_pair hi₀_lt_j₀.ne, Finset.prod_pair hi₀_lt_j₀.ne, hj₀_eq, hτ_i₀, hτ_j₀]
      exact choose_log_supermod (ha hi₀_lt_j₀) (hb hi₀_lt_σi₀) (le_of_lt (hab i₀ (σ i₀)))
    have hcard_lt : (Finset.univ.filter (fun i : Fin k => τ i ≠ i)).card < m := by
      rw [← hm]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨i₀, hi₀S, ?_⟩
        simp [hτ_i₀]
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨Finset.mem_univ x, ?_⟩
        by_cases hx1 : x = i₀
        · subst hx1; exact hi₀_ne
        · by_cases hx2 : x = j₀
          · subst hx2; exact (Finset.mem_filter.mp hj₀S).2
          · rw [hτ_other x hx1 hx2] at hx; exact hx.2
    by_cases hτ1 : τ = 1
    · rw [hτ1] at hstep
      simpa using hstep
    · exact lt_trans hstep (ih _ hcard_lt τ rfl hτ1)

lemma part4 :
    ∀ (k : ℕ) (a b : Fin k → ℕ), StrictMono a → StrictMono b → (∀ i j, b j < a i) →
      ∀ᶠ r : ℝ in Filter.atTop, 0 < minor a b r := by
  intro k a b ha hb hab
  set D : ℝ := ∏ i : Fin k, ((a i).choose (b i) : ℝ)
  have hD_pos : 0 < D := Finset.prod_pos fun i _ =>
    Nat.cast_pos.mpr (Nat.choose_pos (le_of_lt (hab i i)))
  have hratio : ∀ r : ℝ, minor a b r / D ^ r =
      ∑ σ : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((∏ i : Fin k, ((a i).choose (b (σ i)) : ℝ)) / D) ^ r := by
    intro r
    unfold minor
    rw [← Matrix.det_transpose, Matrix.det_apply, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [Matrix.transpose_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
    have hP_nn : 0 ≤ ∏ i : Fin k, ((a i).choose (b (σ i)) : ℝ) :=
      Finset.prod_nonneg fun i _ => by positivity
    rw [mul_div_assoc, Real.div_rpow hP_nn hD_pos.le]
    congr 1
    rw [Real.finsetProd_rpow Finset.univ (fun i => ((a i).choose (b (σ i)) : ℝ)) (fun i _ => by positivity)]
  have htend : Filter.Tendsto (fun r : ℝ => minor a b r / D ^ r) Filter.atTop (nhds 1) := by
    have heq : (fun r : ℝ => minor a b r / D ^ r) =
        fun r : ℝ => ∑ σ : Equiv.Perm (Fin k),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((∏ i : Fin k, ((a i).choose (b (σ i)) : ℝ)) / D) ^ r :=
      funext hratio
    rw [heq]
    have hsum1 : (1 : ℝ) = ∑ σ : Equiv.Perm (Fin k), if σ = 1 then (1 : ℝ) else 0 := by
      simp
    rw [hsum1]
    apply tendsto_finsetSum
    intro σ _
    by_cases hσ : σ = 1
    · subst hσ
      have h1 : (fun r : ℝ =>
          ((Equiv.Perm.sign (1 : Equiv.Perm (Fin k)) : ℤ) : ℝ) *
            ((∏ i : Fin k, ((a i).choose (b ((1 : Equiv.Perm (Fin k)) i)) : ℝ)) / D) ^ r) = fun _ => (1 : ℝ) := by
        ext r
        simp [D, div_self hD_pos.ne']
      simp only [↓reduceIte]
      rw [h1]
      exact tendsto_const_nhds
    · simp only [hσ, ↓reduceIte]
      have hP_lt : (∏ i : Fin k, ((a i).choose (b (σ i)) : ℝ)) < D := by
        have hnat := perm_prod_lt_diag ha hb hab σ hσ
        have hcast : ((∏ i : Fin k, (a i).choose (b (σ i)) : ℕ) : ℝ) <
            ((∏ i : Fin k, (a i).choose (b i) : ℕ) : ℝ) := by exact_mod_cast hnat
        simpa [D, Nat.cast_prod] using hcast
      have hP_nn : 0 ≤ ∏ i : Fin k, ((a i).choose (b (σ i)) : ℝ) :=
        Finset.prod_nonneg fun i _ => by positivity
      have hbase_nn : 0 ≤ (∏ i : Fin k, ((a i).choose (b (σ i)) : ℝ)) / D :=
        div_nonneg hP_nn hD_pos.le
      have hbase_lt : (∏ i : Fin k, ((a i).choose (b (σ i)) : ℝ)) / D < 1 :=
        (div_lt_one hD_pos).mpr hP_lt
      have hlim : Filter.Tendsto (fun r : ℝ => ((∏ i : Fin k, ((a i).choose (b (σ i)) : ℝ)) / D) ^ r)
          Filter.atTop (nhds 0) :=
        tendsto_rpow_atTop_of_base_lt_one _ (by linarith) hbase_lt
      have hlim2 := hlim.const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)
      simpa using hlim2
  have hev : ∀ᶠ r : ℝ in Filter.atTop, (0 : ℝ) < minor a b r / D ^ r :=
    htend.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hev] with r hr
  have hDr : 0 < D ^ r := Real.rpow_pos_of_pos hD_pos r
  exact (div_pos_iff_of_pos_right hDr).mp hr

theorem main_proof :
    (¬ ∀ (k : ℕ) (a b : Fin k → ℕ), StrictMono a → StrictMono b →
      (∀ i j, b j < a i) → ∀ r : ℝ, 0 < r → 0 < minor a b r) ∧
    (∃ r : ℝ, 0 < r ∧ r < 1 ∧ minor ![3, 4, 5] ![0, 1, 2] r < 0 ∧
      ∃ s ∈ Set.Ioo r 1, minor ![3, 4, 5] ![0, 1, 2] s = 0) ∧
    (∀ a b : Fin 3 → ℕ, StrictMono a → StrictMono b → (∀ i j, b j < a i) →
      ∀ r : ℝ, 1 ≤ r → 0 < minor a b r) ∧
    ∀ (k : ℕ) (a b : Fin k → ℕ), StrictMono a → StrictMono b → (∀ i j, b j < a i) →
      ∀ᶠ r : ℝ in Filter.atTop, 0 < minor a b r :=
  ⟨part1, part2, part3, part4⟩

end OMA.P515594

theorem OMA.solution : type_of% @OMA.S_mo_515594.main := OMA.P515594.main_proof
