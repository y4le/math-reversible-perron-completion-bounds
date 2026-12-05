import Minimal.Selection.TwoPeakBounds
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Matrix.Circulant

/-!
# Fixed return laws at two peaks

**Assumes.** A finite reversible stochastic kernel `K` with positive stationary law `π` and two
marked sites `a ≠ b`. Both single-site return laws equal that of the lazy six-cycle:
`(K ^ n) i i = 1/6 + (1/3)(3/4)ⁿ + (1/3)(1/4)ⁿ + (1/6)0ⁿ` for every `n` (`cycleLaw`). The marked
masses are `π a = π b = 1/6` and the direct flow is `K a b = 0`. Heights `sa, sb > 1` are
arbitrary, and the growth rate is `twoPeakGrowth` from `TwoPeakBounds`. No measure theory is
used.

**Derives.** The node polynomial `p(x) = x (x - 1/4)(x - 3/4)(x - 1)` annihilates `e_a` and `e_b`,
because `‖p(K) e_a‖²_π` is `π a` times the law integral of `p²` (`nodePoly_col`). The Lagrange
polynomial of the atom `1` maps `e_a` to the constant `1/6`, which forces `(K³)_ab = (K²)_ab + 1/32`
(`ReturnData.cube`); that of the atom `0` gives `(K²)_ab ≤ 1/16` (`ReturnData.sq_le`). The resolvent
columns `(t - K)⁻¹ e_j` are cubics in `K`, so the marked `2 × 2` resolvent depends only on `m =
(K²)_ab`, and for `t > 1` the growth rate is at most `t` exactly when `I - t C^{1/2} R(t) C^{1/2}`
is positive semidefinite (`ReturnData.growth_le_iff`). Its determinant rises strictly as `m`
decreases. Hence the growth rate lies between the lazy six-cycle marked at distance `3` (`m = 0`)
and at distance `2` (`m = 1/16`) for every pair of heights, with equality at an end exactly at that
value of `m` (`twoPeak_cycleLaw_extrema`). More generally the growth rate is a strictly increasing
function of `m` across all such kernels (`twoPeak_cycleLaw_strictMono`). Both markings meet every
hypothesis; at heights `(2, 2)` the ends are `(7 + √17)/8` and a root of `16 t³ - 40 t² + 28 t - 5`
in `(1.42, 1.43)` (`sixCycle_extremizers`).

**Refutes.** "The lower end needs only the return laws and the zero direct flow." Two disjoint lazy
six-cycles with the marks in different copies have both laws and `K a b = 0` but marked masses
`1/12`. At heights `(2, 2)` their growth rate, a root of `32 t³ - 80 t² + 58 t - 11` in `(187/140,
183/137)`, lies below the antipodal minimum `(7 + √17)/8` (`disjointSix_breaks_extrema`).
-/

namespace Minimal.Selection

open Finset Matrix Polynomial

/-- The single-site return law of the lazy six-cycle: `(K ^ n) i i` is the `n`-th moment of the
law with weights `1/6, 1/3, 1/3, 1/6` at `1, 3/4, 1/4, 0`. -/
def cycleLaw {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (i : ι) : Prop :=
  ∀ n : ℕ, (K ^ n) i i =
    1 / 6 + 1 / 3 * (3 / 4 : ℝ) ^ n + 1 / 3 * (1 / 4 : ℝ) ^ n + 1 / 6 * (0 : ℝ) ^ n

/-- Integration of a polynomial against the four-atom law. -/
noncomputable def lawInt (q : ℝ[X]) : ℝ :=
  1 / 6 * q.eval 1 + 1 / 3 * q.eval (3 / 4) + 1 / 3 * q.eval (1 / 4) + 1 / 6 * q.eval 0

/-- The node polynomial `x (x - 1/4) (x - 3/4) (x - 1)` of the four atoms. -/
noncomputable def nodePoly : ℝ[X] := X ^ 4 - C 2 * X ^ 3 + C (19 / 16) * X ^ 2 - C (3 / 16) * X

/-- The Lagrange polynomial of the atom `1`. -/
noncomputable def lagOne : ℝ[X] := C (16 / 3) * (X ^ 3 - X ^ 2 + C (3 / 16) * X)

/-- The Lagrange polynomial of the atom `0`. -/
noncomputable def lagZero : ℝ[X] :=
  C (-(16 / 3)) * (X ^ 3 - C 2 * X ^ 2 + C (19 / 16) * X - C (3 / 16))

section Moments

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℝ} {π : ι → ℝ}

theorem aeval_monomial_apply (n : ℕ) (c : ℝ) (i j : ι) :
    aeval K (monomial n c) i j = c * (K ^ n) i j := by
  rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_apply,
    smul_eq_mul]

theorem aeval_diag {i : ι} (h : cycleLaw K i) (q : ℝ[X]) : aeval K q i i = lawInt q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Matrix.add_apply, hp, hq, lawInt, eval_add]; ring
  | monomial n c => rw [aeval_monomial_apply, h n]; simp only [lawInt, eval_monomial]; ring

theorem pow_sa (hrev : Reversible K π) (n : ℕ) (i j : ι) :
    π i * (K ^ n) i j = π j * (K ^ n) j i := by
  induction n generalizing i j with
  | zero =>
    simp only [pow_zero, one_apply]
    by_cases h : i = j
    · subst h; rfl
    · simp [h, Ne.symm h]
  | succ n ih =>
    have e1 : (K ^ (n + 1)) i j = ∑ k, (K ^ n) i k * K k j := by rw [pow_succ, mul_apply]
    have e2 : (K ^ (n + 1)) j i = ∑ k, K j k * (K ^ n) k i := by rw [pow_succ', mul_apply]
    rw [e1, e2, mul_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have := ih i k
    have h2 := hrev k j
    calc π i * ((K ^ n) i k * K k j) = (π i * (K ^ n) i k) * K k j := by ring
      _ = (K ^ n) k i * (π k * K k j) := by rw [this]; ring
      _ = π j * (K j k * (K ^ n) k i) := by rw [h2]; ring

theorem aeval_sa (hrev : Reversible K π) (q : ℝ[X]) (i j : ι) :
    π i * aeval K q i j = π j * aeval K q j i := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Matrix.add_apply, mul_add, hp, hq]
  | monomial n c =>
    rw [aeval_monomial_apply, aeval_monomial_apply]
    have := pow_sa hrev n i j
    linear_combination c * this

theorem pow_row_sum (hK : StationaryKernel K π) (n : ℕ) (i : ι) : ∑ j, (K ^ n) i j = 1 := by
  induction n generalizing i with
  | zero => simp [one_apply]
  | succ n ih =>
    simp only [pow_succ', mul_apply]
    rw [sum_comm]
    simp only [← mul_sum, ih, mul_one]
    exact hK.row_sum i

theorem aeval_row_sum (hK : StationaryKernel K π) (q : ℝ[X]) (i : ι) :
    ∑ j, aeval K q i j = q.eval 1 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Matrix.add_apply, sum_add_distrib, hp, hq, eval_add]
  | monomial n c =>
    simp only [aeval_monomial_apply, ← mul_sum, pow_row_sum hK, eval_monomial, one_pow]

/-- `∑ π_i q(K)_{ia} r(K)_{ib} = π_a (q r)(K)_{ab}`. -/
theorem ip_aeval (hrev : Reversible K π) (q r : ℝ[X]) (a b : ι) :
    ∑ i, π i * aeval K q i a * aeval K r i b = π a * aeval K (q * r) a b := by
  rw [map_mul, mul_apply, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [aeval_sa hrev q i a]; ring

omit [DecidableEq ι] in
theorem pos_sum_sq_eq_zero (hπ : ∀ i, 0 < π i) {v : ι → ℝ} (h : ∑ i, π i * v i ^ 2 = 0)
    (i : ι) : v i = 0 := by
  have := (sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hπ i).le (sq_nonneg (v i))).mp h i
    (mem_univ i)
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 (hπ i).ne'
  · exact pow_eq_zero_iff (two_ne_zero) |>.mp h0

theorem lawInt_nodePoly_sq : lawInt (nodePoly * nodePoly) = 0 := by
  simp [lawInt, nodePoly]; norm_num

/-- **Node annihilation.** Matching the return law kills `p(K) e_a` for the node polynomial. -/
theorem nodePoly_col (hK : StationaryKernel K π) (hrev : Reversible K π) {a : ι}
    (h : cycleLaw K a) (i : ι) : aeval K nodePoly i a = 0 := by
  refine pos_sum_sq_eq_zero hK.law_pos (v := fun i => aeval K nodePoly i a) ?_ i
  have := ip_aeval hrev nodePoly nodePoly a a
  rw [aeval_diag h, lawInt_nodePoly_sq, mul_zero] at this
  rw [← this]; exact sum_congr rfl fun i _ => by ring

theorem nodePoly_apply (i j : ι) : aeval K nodePoly i j =
    (K ^ 4) i j - 2 * (K ^ 3) i j + 19 / 16 * (K ^ 2) i j - 3 / 16 * K i j := by
  simp [nodePoly, Matrix.sub_apply, Matrix.add_apply, Algebra.algebraMap_eq_smul_one]

theorem lagOne_apply (i j : ι) :
    aeval K lagOne i j = 16 / 3 * ((K ^ 3) i j - (K ^ 2) i j + 3 / 16 * K i j) := by
  simp [lagOne, Matrix.sub_apply, Matrix.add_apply, Algebra.algebraMap_eq_smul_one]

theorem lagZero_apply (i j : ι) : aeval K lagZero i j = -(16 / 3) *
    ((K ^ 3) i j - 2 * (K ^ 2) i j + 19 / 16 * K i j - 3 / 16 * (1 : Matrix ι ι ℝ) i j) := by
  simp [lagZero, Matrix.sub_apply, Matrix.add_apply, Algebra.algebraMap_eq_smul_one]

/-- The standing hypotheses of the fixed-return-law problem. -/
structure ReturnData (K : Matrix ι ι ℝ) (π : ι → ℝ) (a b : ι) : Prop where
  stat : StationaryKernel K π
  rev : Reversible K π
  ne : a ≠ b
  law_a : cycleLaw K a
  law_b : cycleLaw K b
  mass_a : π a = 1 / 6
  mass_b : π b = 1 / 6
  cross : K a b = 0

theorem ReturnData.pow_symm {a b : ι} (h : ReturnData K π a b) (n : ℕ) :
    (K ^ n) b a = (K ^ n) a b := by
  have := pow_sa h.rev n a b
  rw [h.mass_a, h.mass_b] at this; linarith

/-- The projection onto the atom `1` is the constant `1/6`, so `(K³)_ab = (K²)_ab + 1/32`. -/
theorem ReturnData.cube {a b : ι} (h : ReturnData K π a b) :
    (K ^ 3) a b = (K ^ 2) a b + 1 / 32 := by
  have hv : ∀ i, aeval K lagOne i a - 1 / 6 = 0 := by
    refine pos_sum_sq_eq_zero h.stat.law_pos (v := fun i => aeval K lagOne i a - 1 / 6) ?_
    have h1 := ip_aeval h.rev lagOne lagOne a a
    rw [aeval_diag h.law_a] at h1
    have h2 : ∑ i, π i * aeval K lagOne i a = π a * lagOne.eval 1 := by
      rw [← aeval_row_sum h.stat lagOne a, mul_sum]
      exact sum_congr rfl fun i _ => aeval_sa h.rev lagOne i a
    have hl1 : lawInt (lagOne * lagOne) = 1 / 6 := by simp [lawInt, lagOne]; norm_num
    have hl2 : lagOne.eval 1 = 1 := by norm_num [lagOne]
    rw [hl1, h.mass_a] at h1
    rw [hl2, h.mass_a] at h2
    have hs := h.stat.law_sum
    have : ∑ i, π i * (aeval K lagOne i a - 1 / 6) ^ 2 = ∑ i, π i * aeval K lagOne i a *
        aeval K lagOne i a - 1 / 3 * ∑ i, π i * aeval K lagOne i a + 1 / 36 * ∑ i, π i := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [this, h1, h2, hs]; norm_num
  have := hv b
  rw [lagOne_apply, h.pow_symm 3, h.pow_symm 2,
    show K b a = (K ^ 1) b a by rw [pow_one], h.pow_symm 1, pow_one, h.cross] at this
  linarith

/-- The mixed weight at the atom `0` is at most the diagonal weight: `(K²)_ab ≤ 1/16`. -/
theorem ReturnData.sq_le {a b : ι} (h : ReturnData K π a b) : (K ^ 2) a b ≤ 1 / 16 := by
  have hid : lagZero * lagZero =
      lagZero + (C (256 / 9) * X ^ 2 - C (512 / 9) * X + C (304 / 9)) * nodePoly := by
    apply Polynomial.funext; intro x
    simp [lagZero, nodePoly]; ring
  have hab : aeval K (lagZero * lagZero) a b = aeval K lagZero a b := by
    rw [hid, map_add, Matrix.add_apply, map_mul, mul_apply]
    simp only [nodePoly_col h.stat h.rev h.law_b, mul_zero, sum_const_zero, add_zero]
  have hz : aeval K lagZero a b = 16 / 3 * ((K ^ 2) a b - 1 / 32) := by
    rw [lagZero_apply, h.cube, show K a b = 0 from h.cross, one_apply_ne h.ne]; ring
  have hl : lawInt (lagZero * lagZero) = 1 / 6 := by simp [lawInt, lagZero]; norm_num
  have h0 : 0 ≤ ∑ i, π i * (aeval K lagZero i a - aeval K lagZero i b) ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (h.stat.law_pos i).le (sq_nonneg _)
  have e1 := ip_aeval h.rev lagZero lagZero a a
  have e2 := ip_aeval h.rev lagZero lagZero b b
  have e3 := ip_aeval h.rev lagZero lagZero a b
  rw [aeval_diag h.law_a, hl, h.mass_a] at e1
  rw [aeval_diag h.law_b, hl, h.mass_b] at e2
  rw [hab, hz, h.mass_a] at e3
  have : ∑ i, π i * (aeval K lagZero i a - aeval K lagZero i b) ^ 2 =
      ∑ i, π i * aeval K lagZero i a * aeval K lagZero i a -
        2 * ∑ i, π i * aeval K lagZero i a * aeval K lagZero i b +
        ∑ i, π i * aeval K lagZero i b * aeval K lagZero i b := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [this, e1, e2, e3] at h0
  linarith

end Moments


/-! ### The two-site secular criterion -/

/-- The node polynomial at `t`. -/
noncomputable def nodeVal (t : ℝ) : ℝ := t * (t - 1 / 4) * (t - 3 / 4) * (t - 1)

/-- The diagonal resolvent `[(t - K)⁻¹]_{aa}` of the return law. -/
noncomputable def dRes (t : ℝ) : ℝ := (t ^ 3 - 3 / 2 * t ^ 2 + 9 / 16 * t - 1 / 32) / nodeVal t

/-- The mixed resolvent `[(t - K)⁻¹]_{ab}` when `(K²)_ab = m`. -/
noncomputable def eRes (m t : ℝ) : ℝ := ((t - 1) * m + 1 / 32) / nodeVal t

/-- The weight `1 - 1/s` of a peak of height `s`. -/
noncomputable def cw (s : ℝ) : ℝ := 1 - 1 / s

noncomputable def dA (s t : ℝ) : ℝ := 1 - t * cw s * dRes t

noncomputable def detN (sa sb m t : ℝ) : ℝ :=
  dA sa t * dA sb t - t ^ 2 * cw sa * cw sb * eRes m t ^ 2

/-- The secular criterion: `I - t C^{1/2} R C^{1/2}` is positive semidefinite. -/
def critN (sa sb m t : ℝ) : Prop := 0 ≤ dA sa t ∧ 0 ≤ dA sb t ∧ 0 ≤ detN sa sb m t

theorem nodeVal_pos {t : ℝ} (ht : 1 < t) : 0 < nodeVal t := by
  unfold nodeVal
  have : 0 < t - 1 := by linarith
  have : 0 < t - 3 / 4 := by linarith
  have : 0 < t - 1 / 4 := by linarith
  have : 0 < t := by linarith
  positivity

theorem dRes_pos {t : ℝ} (ht : 1 < t) : 0 < dRes t := by
  refine div_pos ?_ (nodeVal_pos ht)
  have h : 0 < t - 1 := by linarith
  nlinarith [pow_pos h 2, pow_pos h 3]

theorem eRes_pos {m t : ℝ} (ht : 1 < t) (hm : 0 ≤ m) : 0 < eRes m t := by
  refine div_pos ?_ (nodeVal_pos ht)
  have : 0 ≤ (t - 1) * m := mul_nonneg (by linarith) hm
  linarith

theorem eRes_lt {m m' t : ℝ} (ht : 1 < t) (h : m < m') : eRes m t < eRes m' t := by
  unfold eRes
  apply div_lt_div_of_pos_right _ (nodeVal_pos ht)
  nlinarith

theorem eRes_lt_dRes {m t : ℝ} (ht : 1 < t) (hm' : m ≤ 1 / 16) :
    eRes m t < dRes t := by
  unfold eRes dRes
  apply div_lt_div_of_pos_right _ (nodeVal_pos ht)
  have h : 0 < t - 1 := by linarith
  nlinarith [mul_pos h h, mul_pos (mul_pos h h) h]

theorem cw_pos {s : ℝ} (hs : 1 < s) : 0 < cw s := by
  unfold cw; rw [sub_pos, div_lt_one (by linarith)]; exact hs

theorem detN_lt {sa sb m m' t : ℝ} (hsa : 1 < sa) (hsb : 1 < sb) (ht : 1 < t) (hm : 0 ≤ m)
    (h : m < m') : detN sa sb m' t < detN sa sb m t := by
  unfold detN
  have he := eRes_pos ht hm
  have hlt := eRes_lt ht h (t := t)
  have hc : 0 < t ^ 2 * cw sa * cw sb := by
    have := cw_pos hsa; have := cw_pos hsb; positivity
  nlinarith [mul_lt_mul_of_pos_left (mul_self_lt_mul_self he.le hlt) hc]

theorem critN_mono {sa sb m m' t : ℝ} (hsa : 1 < sa) (hsb : 1 < sb) (ht : 1 < t) (hm : 0 ≤ m)
    (h : m ≤ m') (hc : critN sa sb m' t) : critN sa sb m t := by
  refine ⟨hc.1, hc.2.1, ?_⟩
  rcases h.eq_or_lt with rfl | hlt
  · exact hc.2.2
  · exact hc.2.2.trans (detN_lt hsa hsb ht hm hlt).le

theorem continuousAt_dRes {t : ℝ} (ht : 1 < t) : ContinuousAt dRes t := by
  unfold dRes
  exact ContinuousAt.div (by fun_prop) (by unfold nodeVal; fun_prop) (nodeVal_pos ht).ne'

theorem continuousAt_eRes (m : ℝ) {t : ℝ} (ht : 1 < t) : ContinuousAt (eRes m) t := by
  unfold eRes
  exact ContinuousAt.div (by fun_prop) (by unfold nodeVal; fun_prop) (nodeVal_pos ht).ne'

/-- A strict criterion persists slightly below `t₀`. -/
theorem critN_below {sa sb m t₀ : ℝ} (hsa : 1 < sa) (hsb : 1 < sb) (ht : 1 < t₀)
    (hA : 0 ≤ dA sa t₀) (hB : 0 ≤ dA sb t₀)
    (hN : 0 < detN sa sb m t₀) : ∃ t, 1 < t ∧ t < t₀ ∧ critN sa sb m t := by
  have hX : 0 ≤ t₀ ^ 2 * cw sa * cw sb * eRes m t₀ ^ 2 := by
    have := cw_pos hsa; have := cw_pos hsb; positivity
  have hAB : 0 < dA sa t₀ * dA sb t₀ := by unfold detN at hN; linarith
  have hA' : 0 < dA sa t₀ := by
    rcases hA.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul] at hAB; exact absurd hAB (lt_irrefl 0)
    · exact h0
  have hB' : 0 < dA sb t₀ := by
    rcases hB.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at hAB; exact absurd hAB (lt_irrefl 0)
    · exact h0
  have cA : ContinuousAt (dA sa) t₀ := by
    unfold dA; exact (continuousAt_const.sub (continuousAt_id.mul continuousAt_const |>.mul
      (continuousAt_dRes ht)))
  have cB : ContinuousAt (dA sb) t₀ := by
    unfold dA; exact (continuousAt_const.sub (continuousAt_id.mul continuousAt_const |>.mul
      (continuousAt_dRes ht)))
  have cN : ContinuousAt (detN sa sb m) t₀ := by
    unfold detN
    exact (cA.mul cB).sub (((continuousAt_id.pow 2).mul continuousAt_const |>.mul
      continuousAt_const).mul ((continuousAt_eRes m ht).pow 2))
  have ev := (cA.eventually (lt_mem_nhds hA')).and ((cB.eventually (lt_mem_nhds hB')).and
    ((cN.eventually (lt_mem_nhds hN)).and (lt_mem_nhds ht)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨t₀ - min (ε / 2) ((t₀ - 1) / 2), ?_, ?_, ?_⟩
  · have := min_le_right (ε / 2) ((t₀ - 1) / 2); linarith
  · have : 0 < min (ε / 2) ((t₀ - 1) / 2) := lt_min (by linarith) (by linarith)
    linarith
  · have hd : dist (t₀ - min (ε / 2) ((t₀ - 1) / 2)) t₀ < ε := by
      rw [Real.dist_eq, abs_lt]
      have h1 := min_le_left (ε / 2) ((t₀ - 1) / 2)
      have h2 : 0 < min (ε / 2) ((t₀ - 1) / 2) := lt_min (by linarith) (by linarith)
      constructor <;> linarith
    obtain ⟨h1, h2, h3, _⟩ := hball hd
    exact ⟨h1.le, h2.le, h3.le⟩

section Criterion

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℝ} {π : ι → ℝ}

/-- The `j`-th resolvent column `(t - K)⁻¹ e_j`, a cubic in `K` by node annihilation. -/
noncomputable def resCol (K : Matrix ι ι ℝ) (t : ℝ) (j i : ι) : ℝ :=
  ((K ^ 3) i j + (t - 2) * (K ^ 2) i j + (t ^ 2 - 2 * t + 19 / 16) * K i j +
    (t ^ 3 - 2 * t ^ 2 + 19 / 16 * t - 3 / 16) * (1 : Matrix ι ι ℝ) i j) / nodeVal t

theorem resCol_eq {j : ι} (hP : ∀ i, aeval K nodePoly i j = 0) {t : ℝ} (ht : nodeVal t ≠ 0)
    (i : ι) : t * resCol K t j i - ∑ k, K i k * resCol K t j k = (1 : Matrix ι ι ℝ) i j := by
  have hs (n : ℕ) : ∑ k, K i k * (K ^ n) k j = (K ^ (n + 1)) i j := by rw [pow_succ', mul_apply]
  have h1 : ∑ k, K i k * (1 : Matrix ι ι ℝ) k j = K i j := by
    rw [← mul_apply, mul_one]
  have h2 : ∑ k, K i k * K k j = (K ^ 2) i j := by rw [sq, mul_apply]
  have hsum : ∑ k, K i k * resCol K t j k = ((K ^ 4) i j + (t - 2) * (K ^ 3) i j +
      (t ^ 2 - 2 * t + 19 / 16) * (K ^ 2) i j +
      (t ^ 3 - 2 * t ^ 2 + 19 / 16 * t - 3 / 16) * K i j) / nodeVal t := by
    simp only [resCol, mul_div_assoc', ← sum_div, mul_add, sum_add_distrib]
    congr 1
    simp only [mul_left_comm (K i _) (_ : ℝ), ← mul_sum, hs, h1, h2]
  have hP' := hP i
  rw [nodePoly_apply] at hP'
  rw [hsum, resCol]
  field_simp
  unfold nodeVal at *
  linear_combination (-16 : ℝ) * hP'

theorem ReturnData.realizes {a b : ι} (h : ReturnData K π a b) : Realizes sixData K π a b := by
  refine ⟨h.stat, h.rev, h.ne, h.mass_a, h.mass_b, ?_, ?_, ?_⟩
  · have := h.law_a 1; rw [pow_one] at this; rw [this]; simp [sixData]; norm_num
  · have := h.law_b 1; rw [pow_one] at this; rw [this]; simp [sixData]; norm_num
  · rw [h.mass_a, h.cross]; simp [sixData]

theorem ReturnData.res_aa {a b : ι} (h : ReturnData K π a b) {t : ℝ} :
    resCol K t a a = dRes t := by
  have l1 := h.law_a 1; have l2 := h.law_a 2; have l3 := h.law_a 3
  rw [pow_one] at l1
  simp only [resCol, dRes, l1, l2, l3, one_apply_eq]
  congr 1; norm_num; ring

theorem ReturnData.res_bb {a b : ι} (h : ReturnData K π a b) {t : ℝ} :
    resCol K t b b = dRes t := by
  have l1 := h.law_b 1; have l2 := h.law_b 2; have l3 := h.law_b 3
  rw [pow_one] at l1
  simp only [resCol, dRes, l1, l2, l3, one_apply_eq]
  congr 1; norm_num; ring

theorem ReturnData.res_ab {a b : ι} (h : ReturnData K π a b) {t : ℝ} :
    resCol K t a b = eRes ((K ^ 2) a b) t := by
  have hba : K b a = 0 := by rw [← pow_one K, h.pow_symm 1, pow_one, h.cross]
  simp only [resCol, eRes, h.pow_symm 3, h.pow_symm 2, hba, one_apply_ne h.ne.symm, h.cube]
  congr 1; ring

theorem ReturnData.res_ba {a b : ι} (h : ReturnData K π a b) {t : ℝ} :
    resCol K t b a = eRes ((K ^ 2) a b) t := by
  simp only [resCol, eRes, h.cross, one_apply_ne h.ne, h.cube]
  congr 1; ring

omit [Fintype ι] in
theorem psd_two {B11 B12 B22 x y : ℝ} (h11 : 0 ≤ B11) (h22 : 0 ≤ B22)
    (hdet : B12 ^ 2 ≤ B11 * B22) : 0 ≤ B11 * x ^ 2 + 2 * B12 * x * y + B22 * y ^ 2 := by
  rcases h11.eq_or_lt with h0 | hpos
  · have : B12 = 0 := by nlinarith [sq_nonneg B12]
    subst this; rw [← h0]; nlinarith [sq_nonneg y]
  · have : 0 ≤ B11 * (B11 * x ^ 2 + 2 * B12 * x * y + B22 * y ^ 2) := by
      nlinarith [sq_nonneg (B11 * x + B12 * y), mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg y)]
    exact (mul_nonneg_iff_of_pos_left hpos).mp this

omit [Fintype ι] in
theorem not_psd_two {A11 A12 A22 : ℝ} (hdet : A11 * A22 < A12 ^ 2) :
    ∃ x y : ℝ, A11 * x ^ 2 + 2 * A12 * x * y + A22 * y ^ 2 < 0 := by
  rcases lt_trichotomy A11 0 with h | h | h
  · exact ⟨1, 0, by nlinarith⟩
  · subst h
    have : A12 ≠ 0 := by rintro rfl; simp at hdet
    exact ⟨-(A22 + 1), 2 * A12, by nlinarith [sq_pos_of_ne_zero this]⟩
  · exact ⟨A12, -A11, by nlinarith⟩


/-- The shifted form `∑ π f (t f - K f)` without the peak correction. -/
noncomputable def qForm (K : Matrix ι ι ℝ) (π : ι → ℝ) (t : ℝ) (f : ι → ℝ) : ℝ :=
  ∑ i, π i * f i * (t * f i - ∑ j, K i j * f j)

theorem ReturnData.swap {a b : ι} (h : ReturnData K π a b) (f g : ι → ℝ) :
    ∑ i, π i * f i * ∑ j, K i j * g j = ∑ i, π i * g i * ∑ j, K i j * f j := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have := h.rev j i
  linear_combination f j * g i * this

/-- Splitting off a piece vanishing at both peaks. -/
theorem ReturnData.qForm_add {a b : ι} (h : ReturnData K π a b) {t : ℝ} (f₀ g : ι → ℝ)
    (za zb : ℝ)
    (heq : ∀ i, t * f₀ i - ∑ j, K i j * f₀ j =
      za * (1 : Matrix ι ι ℝ) i a + zb * (1 : Matrix ι ι ℝ) i b)
    (hga : g a = 0) (hgb : g b = 0) :
    qForm K π t (fun i => f₀ i + g i) = 1 / 6 * (za * f₀ a + zb * f₀ b) + qForm K π t g := by
  have hcross : ∑ i, π i * g i * (t * f₀ i - ∑ j, K i j * f₀ j) = 0 := by
    simp only [heq, mul_add, sum_add_distrib, mul_comm _ ((1 : Matrix ι ι ℝ) _ _), ← mul_assoc]
    simp [one_apply, hga, hgb]
  have hf0 : qForm K π t f₀ = 1 / 6 * (za * f₀ a + zb * f₀ b) := by
    simp only [qForm, heq, mul_add, sum_add_distrib]
    simp [one_apply, h.mass_a, h.mass_b]; ring
  have hsw := h.swap f₀ g
  have : qForm K π t (fun i => f₀ i + g i) =
      qForm K π t f₀ + (∑ i, π i * g i * (t * f₀ i - ∑ j, K i j * f₀ j) +
        ∑ i, π i * g i * (t * f₀ i - ∑ j, K i j * f₀ j)) + qForm K π t g := by
    simp only [qForm, mul_add, add_mul, sum_add_distrib, mul_sub, sum_sub_distrib, mul_sum]
    simp only [mul_sum] at hsw
    have e1 : ∑ i, π i * f₀ i * (t * g i) = ∑ i, π i * g i * (t * f₀ i) :=
      sum_congr rfl fun i _ => by ring
    linear_combination e1 - hsw
  rw [this, hcross, hf0]; ring

theorem ReturnData.qForm_nonneg {a b : ι} (h : ReturnData K π a b) {t : ℝ} (ht : 1 ≤ t)
    (g : ι → ℝ) : 0 ≤ qForm K π t g := by
  have hF : FlowOK (fun i j => π i * K i j) :=
    ⟨fun i j => mul_nonneg (h.stat.law_pos i).le (h.stat.nonneg i j), h.rev⟩
  have hb := abs_flowNum_le hF (D := fun _ => 1) (fun _ => one_pos) (M := 1) (fun _ => le_rfl) g
  have hm (i : ι) : flowMass (fun i j => π i * K i j) i = π i := by
    show ∑ j, π i * K i j = π i
    rw [← mul_sum, h.stat.row_sum i, mul_one]
  have hnum : flowNum (fun i j => π i * K i j) g = ∑ i, π i * g i * ∑ j, K i j * g j := by
    simp only [flowNum, mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hden : flowDen (fun i j => π i * K i j) (fun _ => 1) g = ∑ i, π i * g i * g i := by
    simp only [flowDen, hm, div_one]; exact sum_congr rfl fun i _ => by ring
  rw [hnum, hden, one_mul] at hb
  have hq : qForm K π t g = t * ∑ i, π i * g i * g i - ∑ i, π i * g i * ∑ j, K i j * g j := by
    simp only [qForm, mul_sub, sum_sub_distrib, mul_sum]
    congr 1; exact sum_congr rfl fun i _ => by ring
  have hpos : 0 ≤ ∑ i, π i * g i * g i := sum_nonneg fun i _ => by
    rw [mul_assoc]; exact mul_nonneg (h.stat.law_pos i).le (mul_self_nonneg (g i))
  rw [hq]
  nlinarith [(le_abs_self _).trans hb]

/-- The shifted Rayleigh form `t · den - num` is `qForm` minus the peak corrections. -/
theorem ReturnData.phi_eq {a b : ι} (h : ReturnData K π a b) (sa sb t : ℝ) (f : ι → ℝ) :
    t * flowDen (fun i j => π i * K i j) (twoPeakFit a b sa sb) f -
        flowNum (fun i j => π i * K i j) f =
      qForm K π t f - t * cw sa * (1 / 6) * f a ^ 2 - t * cw sb * (1 / 6) * f b ^ 2 := by
  have hm (i : ι) : flowMass (fun i j => π i * K i j) i = π i := by
    show ∑ j, π i * K i j = π i
    rw [← mul_sum, h.stat.row_sum i, mul_one]
  have hpt (i : ι) : flowMass (fun i j => π i * K i j) i * f i ^ 2 / twoPeakFit a b sa sb i =
      π i * f i ^ 2 - (if i = a then cw sa * (π i * f i ^ 2) else 0) -
        (if i = b then cw sb * (π i * f i ^ 2) else 0) := by
    rw [hm]; unfold twoPeakFit cw
    by_cases ha : i = a
    · subst ha; simp [h.ne]; field_simp; ring
    · by_cases hb : i = b
      · subst hb; simp [ha]; field_simp; ring
      · simp [ha, hb]
  have hden : flowDen (fun i j => π i * K i j) (twoPeakFit a b sa sb) f =
      ∑ i, π i * f i ^ 2 - cw sa * (1 / 6) * f a ^ 2 - cw sb * (1 / 6) * f b ^ 2 := by
    unfold flowDen
    rw [sum_congr rfl fun i _ => hpt i, sum_sub_distrib, sum_sub_distrib]
    simp [sum_ite_eq', h.mass_a, h.mass_b]; ring
  have hnum : flowNum (fun i j => π i * K i j) f = ∑ i, π i * f i * ∑ j, K i j * f j := by
    simp only [flowNum, mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hq : qForm K π t f = t * ∑ i, π i * f i ^ 2 - ∑ i, π i * f i * ∑ j, K i j * f j := by
    simp only [qForm, mul_sub, sum_sub_distrib, mul_sum]
    congr 1; exact sum_congr rfl fun i _ => by ring
  rw [hden, hnum, hq]; ring


theorem ReturnData.sq_nonneg' {a b : ι} (h : ReturnData K π a b) : 0 ≤ (K ^ 2) a b := by
  rw [sq, mul_apply]; exact sum_nonneg fun k _ => mul_nonneg (h.stat.nonneg _ _) (h.stat.nonneg _ _)

/-- The combination `za (t - K)⁻¹ e_a + zb (t - K)⁻¹ e_b`. -/
noncomputable def resComb (K : Matrix ι ι ℝ) (t : ℝ) (a b : ι) (za zb : ℝ) (i : ι) : ℝ :=
  za * resCol K t a i + zb * resCol K t b i

theorem ReturnData.resComb_eq {a b : ι} (h : ReturnData K π a b) {t : ℝ} (ht : 1 < t)
    (za zb : ℝ) (i : ι) :
    t * resComb K t a b za zb i - ∑ j, K i j * resComb K t a b za zb j =
      za * (1 : Matrix ι ι ℝ) i a + zb * (1 : Matrix ι ι ℝ) i b := by
  have ha := resCol_eq (nodePoly_col h.stat h.rev h.law_a) (nodeVal_pos ht).ne' i
  have hb := resCol_eq (nodePoly_col h.stat h.rev h.law_b) (nodeVal_pos ht).ne' i
  simp only [resComb, mul_add, sum_add_distrib, mul_left_comm (K i _) za,
    mul_left_comm (K i _) zb, ← mul_sum]
  linear_combination za * ha + zb * hb

/-- **Secular criterion.** For `t > 1` the growth rate is at most `t` exactly when
`I - t C^{1/2} R(t) C^{1/2}` is positive semidefinite, where `R(t)` is the `2 × 2` resolvent of
the marked pair and depends only on `m = (K²)_ab`. -/
theorem ReturnData.growth_le_iff {a b : ι} (h : ReturnData K π a b) {sa sb : ℝ} (hsa : 1 < sa)
    (hsb : 1 < sb) {t : ℝ} (ht : 1 < t) :
    twoPeakGrowth K π a b sa sb ≤ t ↔ critN sa sb ((K ^ 2) a b) t := by
  set m := (K ^ 2) a b
  have hm0 : 0 ≤ m := h.sq_nonneg'
  have hm1 : m ≤ 1 / 16 := h.sq_le
  have hR := h.realizes.flow
  have hD := twoPeakFit_pos (a := a) (b := b) hsa hsb
  have hM := twoPeakFit_le (a := a) (b := b) hsa hsb
  set F : Matrix ι ι ℝ := fun i j => π i * K i j
  set D := twoPeakFit a b sa sb
  have hgrow : twoPeakGrowth K π a b sa sb ≤ t ↔ ∀ f, flowNum F f ≤ t * flowDen F D f :=
    ⟨fun hg f => (flowNum_le_growth hR.ok hD hM f).trans
      (mul_le_mul_of_nonneg_right hg (flowDen_nonneg hR.ok hD f)),
     fun hall => flowGrowth_le ⟨_, hR.den_one_pos sixData_feasible hsa hsb⟩ fun f _ => hall f⟩
  rw [hgrow]
  set d := dRes t
  set e := eRes m t
  have hd := dRes_pos ht
  have he := eRes_pos ht hm0
  have hde := eRes_lt_dRes ht hm1 (m := m)
  have hδ : 0 < d ^ 2 - e ^ 2 := by nlinarith
  have ca := cw_pos hsa
  have cb := cw_pos hsb
  have ht0 : 0 < t := by linarith
  -- Values of the resolvent combination at the peaks.
  have hval (za zb : ℝ) : resComb K t a b za zb a = za * d + zb * e ∧
      resComb K t a b za zb b = za * e + zb * d := by
    simp only [resComb, h.res_aa, h.res_ba, h.res_ab, h.res_bb]; exact ⟨rfl, rfl⟩
  -- The shifted form of a resolvent combination.
  have hphi0 (za zb : ℝ) : t * flowDen F D (resComb K t a b za zb) -
      flowNum F (resComb K t a b za zb) =
        1 / 6 * ((za * (za * d + zb * e) + zb * (za * e + zb * d)) -
          t * (cw sa * (za * d + zb * e) ^ 2 + cw sb * (za * e + zb * d) ^ 2)) := by
    rw [h.phi_eq]
    have := h.qForm_add (t := t) (resComb K t a b za zb) (fun _ => 0) za zb
      (h.resComb_eq ht za zb) rfl rfl
    simp only [add_zero] at this
    have hq0 : qForm K π t (fun _ => 0) = 0 := by simp [qForm]
    rw [this, hq0, (hval za zb).1, (hval za zb).2]; ring
  constructor
  · -- Necessity: a failing criterion gives a trial vector above `t`.
    intro hall
    by_contra hc
    have hneg : ∃ za zb : ℝ, (za * (za * d + zb * e) + zb * (za * e + zb * d)) -
        t * (cw sa * (za * d + zb * e) ^ 2 + cw sb * (za * e + zb * d) ^ 2) < 0 := by
      simp only [critN, not_and_or, not_le] at hc
      rcases hc with hA | hB | hN
      · refine ⟨1, 0, ?_⟩
        simp only [dA] at hA
        nlinarith [mul_pos (mul_pos ht0 cb) (mul_pos he he), mul_pos hd (neg_pos.mpr hA)]
      · refine ⟨0, 1, ?_⟩
        simp only [dA] at hB
        nlinarith [mul_pos (mul_pos ht0 ca) (mul_pos he he), mul_pos hd (neg_pos.mpr hB)]
      · obtain ⟨x, y, hxy⟩ := not_psd_two (A11 := d - t * (cw sa * d ^ 2 + cw sb * e ^ 2))
          (A12 := e - t * (cw sa * d * e + cw sb * e * d))
          (A22 := d - t * (cw sa * e ^ 2 + cw sb * d ^ 2)) (by
            have hdet : (d - t * (cw sa * d ^ 2 + cw sb * e ^ 2)) *
                (d - t * (cw sa * e ^ 2 + cw sb * d ^ 2)) -
                (e - t * (cw sa * d * e + cw sb * e * d)) ^ 2 =
                (d ^ 2 - e ^ 2) * detN sa sb m t := by
              simp only [detN, dA]; ring
            nlinarith [mul_neg_of_pos_of_neg hδ hN])
        exact ⟨x, y, by nlinarith [hxy]⟩
    obtain ⟨za, zb, hz⟩ := hneg
    have := hall (resComb K t a b za zb)
    have h2 := hphi0 za zb
    linarith
  · -- Sufficiency: complete the square around the resolvent combination.
    rintro ⟨hA, hB, hN⟩ f
    set δ := d ^ 2 - e ^ 2
    set za := (d * f a - e * f b) / δ
    set zb := (d * f b - e * f a) / δ
    set f₀ := resComb K t a b za zb
    have hza : za * δ = d * f a - e * f b := div_mul_cancel₀ _ hδ.ne'
    have hzb : zb * δ = d * f b - e * f a := div_mul_cancel₀ _ hδ.ne'
    have hf0a : f₀ a = f a := by
      show resComb K t a b za zb a = f a
      rw [(hval za zb).1]
      apply mul_right_cancel₀ hδ.ne'
      simp only [δ] at hza hzb ⊢
      linear_combination d * hza + e * hzb
    have hf0b : f₀ b = f b := by
      show resComb K t a b za zb b = f b
      rw [(hval za zb).2]
      apply mul_right_cancel₀ hδ.ne'
      simp only [δ] at hza hzb ⊢
      linear_combination e * hza + d * hzb
    set g : ι → ℝ := fun i => f i - f₀ i
    have hfg : f = fun i => f₀ i + g i := by funext i; simp [g]
    have hga : g a = 0 := by simp [g, hf0a]
    have hgb : g b = 0 := by simp [g, hf0b]
    have hsplit := h.qForm_add (t := t) f₀ g za zb (h.resComb_eq ht za zb) hga hgb
    have hg0 := h.qForm_nonneg ht.le g
    have key : 0 ≤ (za * f a + zb * f b) - t * (cw sa * f a ^ 2 + cw sb * f b ^ 2) := by
      have hB' := psd_two (B11 := d - t * δ * cw sa) (B12 := -e) (B22 := d - t * δ * cw sb)
        (x := f a) (y := f b)
        (by have : d - t * δ * cw sa = d * dA sa t + t * cw sa * e ^ 2 := by
              simp only [dA, δ]; ring
            rw [this]; positivity)
        (by have : d - t * δ * cw sb = d * dA sb t + t * cw sb * e ^ 2 := by
              simp only [dA, δ]; ring
            rw [this]; positivity)
        (by have : (d - t * δ * cw sa) * (d - t * δ * cw sb) - (-e) ^ 2 = δ * detN sa sb m t := by
              simp only [detN, dA, δ]; ring
            nlinarith [mul_nonneg hδ.le hN])
      have : za * f a + zb * f b - t * (cw sa * f a ^ 2 + cw sb * f b ^ 2) =
          ((d - t * δ * cw sa) * f a ^ 2 + 2 * (-e) * f a * f b + (d - t * δ * cw sb) * f b ^ 2) /
            δ := by
        rw [eq_div_iff hδ.ne']
        linear_combination f a * hza + f b * hzb
      rw [this]; exact div_nonneg hB' hδ.le
    have hphi := h.phi_eq sa sb t f
    rw [hfg] at hphi
    simp only at hphi
    rw [hsplit, hf0a, hf0b, hga, hgb] at hphi
    rw [hfg]
    nlinarith [hphi, key, hg0]

end Criterion


/-! ### The lazy six-cycle -/

/-- Recurrence of the four-atom moments. -/
noncomputable def lawVal (n : ℕ) : ℝ :=
  1 / 6 + 1 / 3 * (3 / 4 : ℝ) ^ n + 1 / 3 * (1 / 4 : ℝ) ^ n + 1 / 6 * (0 : ℝ) ^ n

theorem lawVal_rec (n : ℕ) : lawVal (n + 4) =
    2 * lawVal (n + 3) - 19 / 16 * lawVal (n + 2) + 3 / 16 * lawVal (n + 1) := by
  simp only [lawVal, pow_succ, mul_zero]; ring

section CycleLaw

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℝ}

theorem pow_rec (hrec : ∀ i j, (K ^ 4) i j =
      2 * (K ^ 3) i j - 19 / 16 * (K ^ 2) i j + 3 / 16 * K i j) (n : ℕ) (i j : ι) :
    (K ^ (n + 4)) i j =
      2 * (K ^ (n + 3)) i j - 19 / 16 * (K ^ (n + 2)) i j + 3 / 16 * (K ^ (n + 1)) i j := by
  rw [pow_add, pow_add, pow_add, pow_add, mul_apply, mul_apply, mul_apply, mul_apply]
  simp only [hrec, pow_one, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, mul_sum]
  congr 1; congr 1
  all_goals exact sum_congr rfl fun k _ => by ring

/-- Matching the first three moments and the node recurrence gives the full return law. -/
theorem cycleLaw_of_rec (hrec : ∀ i j, (K ^ 4) i j =
      2 * (K ^ 3) i j - 19 / 16 * (K ^ 2) i j + 3 / 16 * K i j) {i : ι}
    (h1 : K i i = 1 / 2) (h2 : (K ^ 2) i i = 3 / 8) (h3 : (K ^ 3) i i = 5 / 16) :
    cycleLaw K i := by
  have key : ∀ n, (K ^ n) i i = lawVal n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n, ih with
      | 0, _ => simp [lawVal]; norm_num
      | 1, _ => rw [pow_one, h1]; simp [lawVal]; norm_num
      | 2, _ => rw [h2]; simp [lawVal]; norm_num
      | 3, _ => rw [h3]; simp [lawVal]; norm_num
      | n + 4, ih =>
        rw [pow_rec hrec, ih (n + 3) (by omega), ih (n + 2) (by omega), ih (n + 1) (by omega),
          lawVal_rec]
  exact key

end CycleLaw

/-- The generating vector of the lazy six-cycle as a circulant matrix. -/
noncomputable def sixVec : Fin 6 → ℝ := ![1 / 2, 1 / 4, 0, 0, 0, 1 / 4]

theorem lazySix_eq : lazySix = circulant sixVec := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lazySix, circulant_apply, sixVec]

theorem lazySix_sq : lazySix ^ 2 = circulant ![3 / 8, 1 / 4, 1 / 16, 0, 1 / 16, 1 / 4] := by
  rw [sq, lazySix_eq, circulant_mul]; congr 1
  ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_six, circulant_apply, sixVec] <;>
    norm_num

theorem lazySix_cube :
    lazySix ^ 3 = circulant ![5 / 16, 15 / 64, 3 / 32, 1 / 32, 3 / 32, 15 / 64] := by
  rw [pow_succ, lazySix_sq, lazySix_eq, circulant_mul]; congr 1
  ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_six, circulant_apply, sixVec] <;>
    norm_num

theorem lazySix_four :
    lazySix ^ 4 = circulant ![35 / 128, 7 / 32, 29 / 256, 1 / 16, 29 / 256, 7 / 32] := by
  rw [pow_succ, lazySix_cube, lazySix_eq, circulant_mul]; congr 1
  ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_six, circulant_apply, sixVec] <;>
    norm_num

theorem lazySix_rec (i j : Fin 6) : (lazySix ^ 4) i j =
    2 * (lazySix ^ 3) i j - 19 / 16 * (lazySix ^ 2) i j + 3 / 16 * lazySix i j := by
  rw [lazySix_four, lazySix_cube, lazySix_sq, lazySix_eq]
  simp only [circulant_apply]
  generalize i - j = k
  fin_cases k <;> simp [sixVec] <;> norm_num

theorem lazySix_cycleLaw (i : Fin 6) : cycleLaw lazySix i := by
  refine cycleLaw_of_rec lazySix_rec ?_ ?_ ?_
  · rw [lazySix_eq]; simp [circulant_apply, sixVec]
  · rw [lazySix_sq]; simp [circulant_apply]
  · rw [lazySix_cube]; simp [circulant_apply]

/-- Both markings of the lazy six-cycle satisfy the fixed-return-law hypotheses. -/
theorem sixFar_data : ReturnData lazySix (fun _ => 1 / 6) 0 3 := by
  obtain ⟨hR, -⟩ := antipodalSix_attains_floor
  exact ⟨hR.stat, hR.rev, by decide, lazySix_cycleLaw 0, lazySix_cycleLaw 3, rfl, rfl,
    by simp [lazySix]⟩

theorem sixNear_data : ReturnData lazySix (fun _ => 1 / 6) 0 2 := by
  obtain ⟨hR, -⟩ := antipodalSix_attains_floor
  exact ⟨hR.stat, hR.rev, by decide, lazySix_cycleLaw 0, lazySix_cycleLaw 2, rfl, rfl,
    by simp [lazySix]⟩

theorem sixFar_sq : (lazySix ^ 2) 0 3 = 0 := by rw [lazySix_sq]; simp [circulant_apply]

theorem sixNear_sq : (lazySix ^ 2) 0 2 = 1 / 16 := by
  rw [lazySix_sq]; simp [circulant_apply]


/-! ### Sharp endpoints for every pair of heights -/

theorem ReturnData.one_lt {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℝ}
    {π : ι → ℝ} {a b : ι} (h : ReturnData K π a b) {sa sb : ℝ} (hsa : 1 < sa) (hsb : 1 < sb) :
    1 < twoPeakGrowth K π a b sa sb :=
  h.realizes.flow.one_lt sixData_feasible hsa hsb

/-- **Capstone 1.** Fix both single-site return laws to that of the lazy six-cycle, the marked
masses to `1/6` and the direct flow to `0`. For every pair of heights `sa, sb > 1` the growth rate
lies between the lazy six-cycle marked at distance `3` and at distance `2`. It equals the lower
end exactly when `(K²)_ab = 0` and the upper end exactly when `(K²)_ab = 1/16`. -/
theorem twoPeak_cycleLaw_extrema {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℝ}
    {π : ι → ℝ} {a b : ι} (hst : StationaryKernel K π) (hrev : Reversible K π) (hab : a ≠ b)
    (hla : cycleLaw K a) (hlb : cycleLaw K b) (hπa : π a = 1 / 6) (hπb : π b = 1 / 6)
    (hKab : K a b = 0) {sa sb : ℝ} (hsa : 1 < sa) (hsb : 1 < sb) :
    twoPeakGrowth lazySix (fun _ => 1 / 6) 0 3 sa sb ≤ twoPeakGrowth K π a b sa sb ∧
    twoPeakGrowth K π a b sa sb ≤ twoPeakGrowth lazySix (fun _ => 1 / 6) 0 2 sa sb ∧
    (twoPeakGrowth K π a b sa sb = twoPeakGrowth lazySix (fun _ => 1 / 6) 0 3 sa sb ↔
      (K ^ 2) a b = 0) ∧
    (twoPeakGrowth K π a b sa sb = twoPeakGrowth lazySix (fun _ => 1 / 6) 0 2 sa sb ↔
      (K ^ 2) a b = 1 / 16) := by
  have h : ReturnData K π a b := ⟨hst, hrev, hab, hla, hlb, hπa, hπb, hKab⟩
  set G := twoPeakGrowth K π a b sa sb
  set A := twoPeakGrowth lazySix (fun _ => 1 / 6) 0 3 sa sb
  set B := twoPeakGrowth lazySix (fun _ => 1 / 6) 0 2 sa sb
  set m := (K ^ 2) a b
  have hm0 : 0 ≤ m := h.sq_nonneg'
  have hm1 : m ≤ 1 / 16 := h.sq_le
  have hG1 : 1 < G := h.one_lt hsa hsb
  have hA1 : 1 < A := sixFar_data.one_lt hsa hsb
  have hB1 : 1 < B := sixNear_data.one_lt hsa hsb
  have cG {t : ℝ} (ht : 1 < t) : G ≤ t ↔ critN sa sb m t := h.growth_le_iff hsa hsb ht
  have cA {t : ℝ} (ht : 1 < t) : A ≤ t ↔ critN sa sb 0 t := by
    rw [← sixFar_sq]; exact sixFar_data.growth_le_iff hsa hsb ht
  have cB {t : ℝ} (ht : 1 < t) : B ≤ t ↔ critN sa sb (1 / 16) t := by
    rw [← sixNear_sq]; exact sixNear_data.growth_le_iff hsa hsb ht
  have hAG : A ≤ G := (cA hG1).mpr (critN_mono hsa hsb hG1 le_rfl hm0 ((cG hG1).mp le_rfl))
  have hGB : G ≤ B := (cG hB1).mpr (critN_mono hsa hsb hB1 hm0 hm1 ((cB hB1).mp le_rfl))
  refine ⟨hAG, hGB, ⟨fun hGA => ?_, fun hm => ?_⟩, ⟨fun hGB' => ?_, fun hm => ?_⟩⟩
  · by_contra hne
    have hpos : 0 < m := lt_of_le_of_ne hm0 (Ne.symm hne)
    have hc := (cG hA1).mp hGA.le
    obtain ⟨t, ht1, htA, htc⟩ := critN_below hsa hsb hA1 hc.1 hc.2.1
      (lt_of_le_of_lt hc.2.2 (detN_lt hsa hsb hA1 le_rfl hpos))
    exact absurd ((cA ht1).mpr htc) (not_le.mpr htA)
  · refine le_antisymm ?_ hAG
    exact (cG hA1).mpr (by rw [hm]; exact (cA hA1).mp le_rfl)
  · by_contra hne
    have hlt : m < 1 / 16 := lt_of_le_of_ne hm1 hne
    have hc := (cB hB1).mp le_rfl
    obtain ⟨t, ht1, htB, htc⟩ := critN_below hsa hsb hB1 hc.1 hc.2.1
      (lt_of_le_of_lt hc.2.2 (detN_lt hsa hsb hB1 hm0 hlt))
    have := (cG ht1).mpr htc
    linarith
  · refine le_antisymm hGB ?_
    exact (cB hG1).mpr (by rw [← hm]; exact (cG hG1).mp le_rfl)

/-- **Strict monotonicity.** Any two kernels with the fixed return laws, possibly on different
finite state spaces, are ordered by their two-step cross probability `m = (K²)_ab`: at every pair
of heights `sa, sb > 1` a smaller `m` gives a strictly smaller growth rate, and equal `m` gives
equal growth rates. -/
theorem twoPeak_cycleLaw_strictMono {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {K : Matrix ι ι ℝ} {π : ι → ℝ} {a b : ι} {L : Matrix κ κ ℝ} {ν : κ → ℝ}
    {c d : κ} (h₁ : ReturnData K π a b) (h₂ : ReturnData L ν c d) {sa sb : ℝ} (hsa : 1 < sa)
    (hsb : 1 < sb) :
    ((K ^ 2) a b < (L ^ 2) c d → twoPeakGrowth K π a b sa sb < twoPeakGrowth L ν c d sa sb) ∧
    ((K ^ 2) a b = (L ^ 2) c d → twoPeakGrowth K π a b sa sb = twoPeakGrowth L ν c d sa sb) := by
  have hG₁ := h₁.one_lt hsa hsb
  have hG₂ := h₂.one_lt hsa hsb
  refine ⟨fun hlt => ?_, fun heq => ?_⟩
  · have hc := (h₂.growth_le_iff hsa hsb hG₂).mp le_rfl
    obtain ⟨t, ht1, htG, htc⟩ := critN_below hsa hsb hG₂ hc.1 hc.2.1
      (lt_of_le_of_lt hc.2.2 (detN_lt hsa hsb hG₂ h₁.sq_nonneg' hlt))
    exact lt_of_le_of_lt ((h₁.growth_le_iff hsa hsb ht1).mpr htc) htG
  · have e (t : ℝ) (ht : 1 < t) :
        twoPeakGrowth K π a b sa sb ≤ t ↔ twoPeakGrowth L ν c d sa sb ≤ t := by
      rw [h₁.growth_le_iff hsa hsb ht, h₂.growth_le_iff hsa hsb ht, heq]
    exact le_antisymm ((e _ hG₂).mpr le_rfl) ((e _ hG₁).mp le_rfl)

/-- **Capstone 2.** Both six-cycle markings satisfy every hypothesis of the extremum theorem,
with `(K²)_ab = 0` at distance `3` and `1/16` at distance `2`. At heights `(2, 2)` their growth
rates are `(7 + √17)/8` and a root of `16 t³ - 40 t² + 28 t - 5` in `(1.42, 1.43)`. -/
theorem sixCycle_extremizers :
    StationaryKernel lazySix (fun _ => 1 / 6) ∧ Reversible lazySix (fun _ => 1 / 6) ∧
    (∀ i, cycleLaw lazySix i) ∧ lazySix 0 3 = 0 ∧ lazySix 0 2 = 0 ∧
    (lazySix ^ 2) 0 3 = 0 ∧ (lazySix ^ 2) 0 2 = 1 / 16 ∧
    twoPeakGrowth lazySix (fun _ => 1 / 6) 0 3 2 2 = (7 + √17) / 8 ∧
    ∃ ρ : ℝ, 16 * ρ ^ 3 - 40 * ρ ^ 2 + 28 * ρ - 5 = 0 ∧ 142 / 100 < ρ ∧ ρ < 143 / 100 ∧
      twoPeakGrowth lazySix (fun _ => 1 / 6) 0 2 2 2 = ρ := by
  obtain ⟨hR, hgr, hL, -⟩ := antipodalSix_attains_floor
  refine ⟨hR.stat, hR.rev, lazySix_cycleLaw, by simp [lazySix], by simp [lazySix], sixFar_sq,
    sixNear_sq, hgr.trans hL, ?_⟩
  set f : ℝ → ℝ := fun x => 16 * x ^ 3 - 40 * x ^ 2 + 28 * x - 5
  have hcont : ContinuousOn f (Set.Icc (142 / 100) (143 / 100)) := by fun_prop
  obtain ⟨ρ, ⟨hρ1, hρ2⟩, hρ⟩ := intermediate_value_Ioo (by norm_num) hcont
    (show (0 : ℝ) ∈ Set.Ioo (f (142 / 100)) (f (143 / 100)) by simp only [f]; norm_num)
  simp only [f] at hρ
  refine ⟨ρ, hρ, hρ1, hρ2, ?_⟩
  set x := 2 * ρ - 1
  have hx : 1 < x := by simp only [x]; linarith
  refine twoPeakGrowth_eq_of_eigen hR.stat hR.rev (by norm_num) (by norm_num)
    (v := ![x ^ 3 - x / 2, 2 * x ^ 2 - 1, x ^ 3 - x / 2, x ^ 2, x, x ^ 2]) (fun i => ?_) ?_
  · fin_cases i
    · show 0 < x ^ 3 - x / 2; nlinarith
    · show 0 < 2 * x ^ 2 - 1; nlinarith
    · show 0 < x ^ 3 - x / 2; nlinarith
    · show 0 < x ^ 2; positivity
    · show 0 < x; linarith
    · show 0 < x ^ 2; positivity
  · ext i
    fin_cases i <;>
      simp [lazySix, twoPeakFit, Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.mul_apply,
        Matrix.diagonal_apply, x] <;>
      first | ring1 | linear_combination (-ρ / 2) * hρ


/-! ### Without the marked masses -/

/-- Two disjoint lazy six-cycles, indexed by `(site, copy)`. -/
noncomputable def twoSix : Matrix (Fin 6 × Fin 2) (Fin 6 × Fin 2) ℝ :=
  fun p q => if p.2 = q.2 then lazySix p.1 q.1 else 0

theorem twoSix_pow (n : ℕ) (p q : Fin 6 × Fin 2) :
    (twoSix ^ n) p q = if p.2 = q.2 then (lazySix ^ n) p.1 q.1 else 0 := by
  induction n generalizing p q with
  | zero =>
    rcases p with ⟨i, x⟩; rcases q with ⟨j, y⟩
    simp only [pow_zero, one_apply, Prod.mk.injEq]
    by_cases hx : x = y <;> by_cases hi : i = j <;> simp [hx, hi]
  | succ n ih =>
    rcases p with ⟨i, x⟩; rcases q with ⟨j, y⟩
    rw [pow_succ, mul_apply, Fintype.sum_prod_type, pow_succ, mul_apply]
    simp only [ih, twoSix]
    fin_cases x <;> fin_cases y <;> simp

theorem lazySix_symm (i j : Fin 6) : lazySix i j = lazySix j i := by
  obtain ⟨hR, -⟩ := antipodalSix_attains_floor
  have := hR.rev i j; linarith

/-- **Capstone 3.** Without the marked masses the lower end can fail. Two
disjoint lazy six-cycles with marks in different copies carry both laws and `K a b = 0`, but the
marked masses are `1/12`. At heights `(2, 2)` the growth rate is the single-peak rate, the root of
`32 t³ - 80 t² + 58 t - 11` in `(187/140, 183/137)`, strictly below the antipodal minimum
`(7 + √17)/8` of the extremum theorem. -/
theorem disjointSix_breaks_extrema :
    StationaryKernel twoSix (fun _ => 1 / 12) ∧ Reversible twoSix (fun _ => 1 / 12) ∧
    cycleLaw twoSix (0, 0) ∧ cycleLaw twoSix (0, 1) ∧ twoSix (0, 0) (0, 1) = 0 ∧
    ∃ ρ : ℝ, 32 * ρ ^ 3 - 80 * ρ ^ 2 + 58 * ρ - 11 = 0 ∧ 187 / 140 < ρ ∧ ρ < 183 / 137 ∧
      twoPeakGrowth twoSix (fun _ => 1 / 12) (0, 0) (0, 1) 2 2 = ρ ∧
      ρ < twoPeakGrowth lazySix (fun _ => 1 / 6) 0 3 2 2 := by
  obtain ⟨hR, -⟩ := antipodalSix_attains_floor
  have hst : StationaryKernel twoSix (fun _ => 1 / 12) := by
    refine ⟨fun p q => ?_, fun p => ?_, fun _ => by norm_num, by simp, fun q => ?_⟩
    · unfold twoSix; split_ifs
      · exact hR.stat.nonneg _ _
      · exact le_rfl
    · rcases p with ⟨i, x⟩
      rw [Fintype.sum_prod_type]
      simp only [twoSix]
      fin_cases x <;> simp [hR.stat.row_sum i]
    · rcases q with ⟨j, y⟩
      rw [Fintype.sum_prod_type]
      have hc : ∑ i, lazySix i j = 1 := by
        rw [← hR.stat.row_sum j]; exact sum_congr rfl fun i _ => lazySix_symm i j
      simp only [twoSix]
      fin_cases y <;> simp [← mul_sum, hc]
  have hrev : Reversible twoSix (fun _ => 1 / 12) := fun p q => by
    simp only [twoSix]
    by_cases h : p.2 = q.2
    · simp only [h, ite_true, lazySix_symm]
    · simp only [h, Ne.symm h, ite_false]
  have hlaw (x : Fin 2) : cycleLaw twoSix (0, x) := fun n => by
    rw [twoSix_pow]; simp only [ite_true]; exact lazySix_cycleLaw 0 n
  refine ⟨hst, hrev, hlaw 0, hlaw 1, by simp [twoSix], ?_⟩
  set f : ℝ → ℝ := fun x => 32 * x ^ 3 - 80 * x ^ 2 + 58 * x - 11
  have hcont : ContinuousOn f (Set.Icc (187 / 140) (183 / 137)) := by fun_prop
  obtain ⟨ρ, ⟨hρ1, hρ2⟩, hρ⟩ := intermediate_value_Ioo (by norm_num) hcont
    (show (0 : ℝ) ∈ Set.Ioo (f (187 / 140)) (f (183 / 137)) by simp only [f]; norm_num)
  simp only [f] at hρ
  have hfar := (sixCycle_extremizers).2.2.2.2.2.2.2.1
  refine ⟨ρ, hρ, hρ1, hρ2, ?_, ?_⟩
  · set x := 2 * ρ - 1
    have hx : 1 < x := by simp only [x]; linarith
    set w : Fin 6 → ℝ := ![2 * x ^ 3 - 3 / 2 * x, 2 * x ^ 2 - 1, x, 1, x, 2 * x ^ 2 - 1]
    refine twoPeakGrowth_eq_of_eigen hst hrev (by norm_num) (by norm_num)
      (v := fun p => w p.1) (fun p => ?_) ?_
    · rcases p with ⟨i, _⟩
      fin_cases i
      · show 0 < 2 * x ^ 3 - 3 / 2 * x; nlinarith
      · show 0 < 2 * x ^ 2 - 1; nlinarith
      · show 0 < x; linarith
      · show (0 : ℝ) < 1; norm_num
      · show 0 < x; linarith
      · show 0 < 2 * x ^ 2 - 1; nlinarith
    · ext ⟨i, y⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply,
        Fintype.sum_prod_type, Pi.smul_apply, smul_eq_mul]
      fin_cases i <;> fin_cases y <;>
        simp [twoSix, lazySix, twoPeakFit, Fin.sum_univ_six, Fin.sum_univ_two, w, x] <;>
        first | ring1 | linear_combination (-ρ / 2) * hρ
  · rw [hfar]
    have : (412 : ℝ) / 100 < √17 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith

end Minimal.Selection
