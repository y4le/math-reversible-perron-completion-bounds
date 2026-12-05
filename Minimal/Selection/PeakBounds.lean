import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# Sharp-peak selection bounds

**Assumes.** A finite stochastic kernel `K` with a positive stationary law `π`, a master type
`a` with `α = π a < 1` and stay probability `q = K a a < 1`, sharp-peak fitness `σ > 1` at `a`
and `1` elsewhere, and the selection-mutation operator `K * diagonal w`. Reversibility
`π i K i j = π j K j i` is assumed only where stated.

**Derives.** Stationarity alone gives `π a (1 - K a a) ≤ 1 - π a`
(`stationary_fidelity_lower_bound`). The two-state kernel with stay probability `q` is reversible
with `(K ^ n) 0 0 = α + (1 - α) θ ^ n`, `θ = (q - α)/(1 - α)` (`two_state_lower_witness`), and its
growth rate is exactly the one-point rate `rho1pt` (`two_state_attains`). For a reversible kernel,
the squared `a`-coordinates of an orthonormal eigenbasis of the symmetrization `√π_i K_ij / √π_j`
form a law with mean `q` on eigenvalues at most `1`. Any growth rate `ρ > 1` with an eigenvector
positive at `a` satisfies the resolvent identity `(σ - 1) ∑ μ_r λ_r / (ρ - λ_r) = 1`. Jensen gives
`rho1pt ≤ ρ`. When eigenvalue `1` is simple and the remaining eigenvalues lie in `[x₂, x₁]` with
`x₂ < x₁ < 1`, the two-point resolvent equation has exactly one root `ρ₂ > 1`
(`existsUnique_twoPoint_root`), and the chord bound gives `ρ ≤ ρ₂` (`peak_resolvent_sandwich`).
The Jensen gap equals a positive-weighted sum of the squared eigen-coordinates of
`S e_a - θ e_a - (1 - θ) √(π a) √π`. So `ρ = rho1pt` exactly when every `j ≠ a` enters `a` at the
common rate `K j a = π a (1 - K a a)/(1 - π a)`, without irreducibility or simplicity
(`peak_lower_bound_eq_iff`). A normalized left eigenvector has master frequency
`(ρ - 1)/(σ - 1)` (`master_frequency`).

**Refutes.** "The one-point lower bound holds for every stochastic kernel." The lazy directed
3-cycle has uniform stationary law and `q = 1/2`, but at `σ = 2` its growth rate, the root of
`ρ^3 - 2 ρ^2 + (5/4) ρ - 1/2` near `1.348`, lies below every root above `1` of the one-point
equation, about `1.390` (`directed_cycle_breaks_lower_bound`). Reversibility carries the bound.
-/

namespace Minimal.Selection

open Finset Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A stochastic kernel with a stationary law. Reversibility is not assumed. -/
structure StationaryKernel (K : Matrix ι ι ℝ) (π : ι → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ K i j
  row_sum : ∀ i, ∑ j, K i j = 1
  law_pos : ∀ i, 0 < π i
  law_sum : ∑ i, π i = 1
  stationary : ∀ j, ∑ i, π i * K i j = π j

/-- Stationarity alone forces `π a (1 - K a a) ≤ 1 - π a`: the mass entering `a`
from elsewhere is at most the mass outside `a`. -/
theorem stationary_fidelity_lower_bound {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (h : StationaryKernel K π) (a : ι) : π a * (1 - K a a) ≤ 1 - π a := by
  have hle : ∀ i j, K i j ≤ 1 := fun i j => by
    have := h.row_sum i
    rw [← this]
    exact single_le_sum (fun k _ => h.nonneg i k) (mem_univ j)
  have hst := h.stationary a
  rw [← add_sum_erase _ _ (mem_univ a)] at hst
  have hrest : ∑ i ∈ univ.erase a, π i * K i a ≤ ∑ i ∈ univ.erase a, π i :=
    sum_le_sum fun i _ => mul_le_of_le_one_right (h.law_pos i).le (hle i a)
  have hsum := h.law_sum
  rw [← add_sum_erase _ _ (mem_univ a)] at hsum
  nlinarith

/-- The two-state kernel with stay probability `q` at `0` and stationary law `(α, 1 - α)`. -/
noncomputable def twoState (α q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![q, 1 - q; α * (1 - q) / (1 - α), 1 - α * (1 - q) / (1 - α)]

theorem twoState_pow {α q : ℝ} (hα1 : α < 1) (n : ℕ) :
    twoState α q ^ n = Matrix.of fun i j => ![α, 1 - α] j +
      ((q - α) / (1 - α)) ^ n * ((if i = j then 1 else 0) - ![α, 1 - α] j) := by
  have h1 : (1 - α) ≠ 0 := by linarith
  induction n with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [twoState, Matrix.mul_apply, Fin.sum_univ_two, pow_succ] <;> field_simp <;> ring

/-- For `0 < α < 1`, `0 ≤ q < 1` and `α (1 - q) ≤ 1 - α`, the two-state kernel
with `r = α (1 - q) / (1 - α)` is stochastic and irreducible, reversible with stationary law
`(α, 1 - α)`, stays at `0` with probability `q`, and returns with
`(K ^ n) 0 0 = α + (1 - α) θ ^ n`, `θ = (q - α) / (1 - α)`, for every `n`. -/
theorem two_state_lower_witness {α q : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hq0 : 0 ≤ q)
    (hq1 : q < 1) (hcomp : α * (1 - q) ≤ 1 - α) :
    StationaryKernel (twoState α q) ![α, 1 - α] ∧
    0 < twoState α q 0 1 ∧ 0 < twoState α q 1 0 ∧
    (∀ i j, ![α, 1 - α] i * twoState α q i j = ![α, 1 - α] j * twoState α q j i) ∧
    twoState α q 0 0 = q ∧
    ∀ n : ℕ, (twoState α q ^ n) 0 0 = α + (1 - α) * ((q - α) / (1 - α)) ^ n := by
  have h1 : 0 < 1 - α := by linarith
  have hr : α * (1 - q) / (1 - α) ≤ 1 := (div_le_one h1).mpr hcomp
  have hr0 : 0 < α * (1 - q) / (1 - α) := div_pos (mul_pos hα0 (by linarith)) h1
  refine ⟨⟨fun i j => ?_, fun i => ?_, fun i => ?_, ?_, fun j => ?_⟩, ?_, ?_, fun i j => ?_, ?_,
    fun n => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [twoState] <;> linarith
  · fin_cases i <;> simp [twoState, Fin.sum_univ_two]
  · fin_cases i <;> simp <;> linarith
  · simp [Fin.sum_univ_two]
  · fin_cases j <;> simp [twoState, Fin.sum_univ_two] <;> field_simp <;> ring
  · simp [twoState]; linarith
  · simpa [twoState] using hr0
  · fin_cases i <;> fin_cases j <;> simp [twoState] <;> field_simp
  · simp [twoState]
  · rw [twoState_pow hα1]; simp; ring

/-- Sharp-peak fitness: `σ` at the master type `a`, `1` elsewhere. -/
def peakFitness (a : ι) (σ : ℝ) (i : ι) : ℝ := if i = a then σ else 1

/-- The one-point resolvent `(σ - 1) (α / (t - 1) + (1 - α) θ / (t - θ))`. Its unique root above
`1` of `= 1` is the lower bound `ρ_1pt` on the reversible growth rate. -/
noncomputable def onePoint (α θ σ t : ℝ) : ℝ := (σ - 1) * (α / (t - 1) + (1 - α) * θ / (t - θ))

/-- The lazy directed cycle on three types: stay or advance, each with probability `1/2`. -/
noncomputable def lazyCycle : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => if j = i ∨ j = i + 1 then 1 / 2 else 0

/-- The cycle's one-point resolvent exceeds `1` on `(1, 27/20]`. -/
theorem cycle_onePoint_gt_one {t : ℝ} (h1 : 1 < t) (h2 : t ≤ 27 / 20) :
    1 < onePoint (1 / 3) (1 / 4) 2 t := by
  unfold onePoint
  have ha : 20 / 21 ≤ (1 / 3) / (t - 1) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have hb : 5 / 33 ≤ (1 - 1 / 3) * (1 / 4) / (t - 1 / 4) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  norm_num at ha hb ⊢
  linarith

/-- Without reversibility the one-point lower bound fails. The lazy
directed cycle on `Fin 3` has uniform stationary law and `K 0 0 = 1/2`, so `θ = 1/4`, but at
`σ = 2` the selection-mutation operator `K * diagonal w` has a positive eigenvector whose
eigenvalue `ρ > 1`, the root of `ρ^3 - 2 ρ^2 + (5/4) ρ - 1/2` in `(67/50, 27/20)`, lies strictly
below every root `t > 1` of the one-point equation. -/
theorem directed_cycle_breaks_lower_bound :
    StationaryKernel lazyCycle (fun _ => 1 / 3) ∧ lazyCycle 0 0 = 1 / 2 ∧
    lazyCycle 0 1 ≠ lazyCycle 1 0 ∧
    ∃ (ρ : ℝ) (v : Fin 3 → ℝ), (∀ i, 0 < v i) ∧
      (lazyCycle * diagonal (peakFitness 0 2)) *ᵥ v = ρ • v ∧
      ρ ^ 3 - 2 * ρ ^ 2 + 5 / 4 * ρ - 1 / 2 = 0 ∧ 1 < ρ ∧
      1 < onePoint (1 / 3) (1 / 4) 2 ρ ∧
      ∀ t, 1 < t → onePoint (1 / 3) (1 / 4) 2 t = 1 → ρ < t := by
  refine ⟨⟨fun i j => ?_, fun i => ?_, fun _ => by norm_num, by simp, fun j => ?_⟩,
    by simp [lazyCycle], by simp [lazyCycle], ?_⟩
  · unfold lazyCycle; split_ifs <;> norm_num
  · fin_cases i <;> simp [lazyCycle, Fin.sum_univ_three] <;> norm_num
  · fin_cases j <;> simp [lazyCycle, Fin.sum_univ_three] <;> norm_num
  set f : ℝ → ℝ := fun x => x ^ 3 - 2 * x ^ 2 + 5 / 4 * x - 1 / 2
  have hcont : ContinuousOn f (Set.Icc (67 / 50) (27 / 20)) := by fun_prop
  obtain ⟨ρ, ⟨hρ1, hρ2⟩, hρ⟩ := intermediate_value_Ioo (by norm_num) hcont
    (show (0 : ℝ) ∈ Set.Ioo (f (67 / 50)) (f (27 / 20)) by simp only [f]; norm_num)
  simp only [f] at hρ
  refine ⟨ρ, ![1, 2 * (ρ - 1), (ρ - 1) * (4 * ρ - 2)], fun i => ?_, ?_, hρ, by linarith,
    cycle_onePoint_gt_one (by linarith) hρ2.le, fun t ht heq => ?_⟩
  · fin_cases i
    · simp
    · simp; linarith
    · simp; nlinarith
  · ext i
    fin_cases i <;>
      simp [lazyCycle, peakFitness, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.mul_apply, Matrix.diagonal_apply] <;>
        first | ring1 | linear_combination (-4) * hρ
  · by_contra hle
    have := cycle_onePoint_gt_one ht ((_root_.not_lt.mp hle).trans hρ2.le)
    linarith

/-! ### Resolvent identity in an orthonormal eigenbasis -/

section Eigenbasis

variable {R : Type*} [Fintype R] {S : Matrix ι ι ℝ} {u : R → ι → ℝ} {lam : R → ℝ}

/-- Coordinates `c r = ⟨u r, y⟩` reconstruct `y` coordinatewise. -/
def Expands (u : R → ι → ℝ) : Prop := ∀ (y : ι → ℝ) (i : ι), y i = ∑ r, (∑ j, u r j * y j) * u r i

theorem expands_weights_sum (hexp : Expands u) (a : ι) : ∑ r, u r a ^ 2 = 1 := by
  have h := hexp (Pi.single a 1) a
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at h
  rw [h]; exact sum_congr rfl fun r _ => by ring

omit [DecidableEq ι] in
/-- In a symmetric matrix, `⟨u, S y⟩ = λ ⟨u, y⟩` for an eigenvector `u` with eigenvalue `λ`. -/
theorem inner_symm_eig (hS : ∀ i j, S i j = S j i) {w : ι → ℝ} {l : ℝ}
    (hw : S *ᵥ w = l • w) (y : ι → ℝ) :
    ∑ i, w i * ∑ j, S i j * y j = l * ∑ j, w j * y j := by
  have h (j : ι) : ∑ i, w i * S i j = l * w j := by
    have := congrFun hw j
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [← this]; exact sum_congr rfl fun i _ => by rw [hS i j, mul_comm]
  simp_rw [mul_sum]
  rw [sum_comm]
  simp_rw [← mul_assoc, ← sum_mul, h]

omit [DecidableEq ι] in
theorem expands_diag (hexp : Expands u) (hS : ∀ i j, S i j = S j i)
    (heig : ∀ r, S *ᵥ u r = lam r • u r) (a : ι) : ∑ r, u r a ^ 2 * lam r = S a a := by
  have h := hexp (fun j => S j a) a
  rw [h]
  refine sum_congr rfl fun r _ => ?_
  have := congrFun (heig r) a
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
  have h2 : ∑ j, u r j * S j a = lam r * u r a := by
    rw [← this]; exact sum_congr rfl fun j _ => by rw [hS j a, mul_comm]
  rw [h2]; ring

/-- **Resolvent identity.** If `ρ y = S y + κ S e_a` and `ρ` is no eigenvalue, then
`y a = κ ∑ r, (u r a)^2 λ_r / (ρ - λ_r)`. -/
theorem expands_resolvent (hexp : Expands u) (hS : ∀ i j, S i j = S j i)
    (heig : ∀ r, S *ᵥ u r = lam r • u r) {y : ι → ℝ} {ρ κ : ℝ} {a : ι}
    (hy : ∀ i, ρ * y i = ∑ j, S i j * y j + κ * S i a) (hρ : ∀ r, lam r ≠ ρ) :
    y a = κ * ∑ r, u r a ^ 2 * (lam r / (ρ - lam r)) := by
  have hc (r : R) : (∑ j, u r j * y j) = κ * lam r * u r a / (ρ - lam r) := by
    have hsub : ρ - lam r ≠ 0 := sub_ne_zero.mpr (hρ r).symm
    rw [eq_div_iff hsub]
    have h1 := inner_symm_eig hS (heig r) y
    have h2 := inner_symm_eig hS (heig r) (Pi.single a 1)
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
      ite_true] at h2
    have h3 : ρ * ∑ j, u r j * y j = ∑ i, u r i * (∑ j, S i j * y j + κ * S i a) := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [← hy i]; ring
    simp only [mul_add, sum_add_distrib, h1] at h3
    rw [show ∑ i, u r i * (κ * S i a) = κ * ∑ i, u r i * S i a by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring, h2] at h3
    linarith
  rw [hexp y a, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [hc r]
  have hsub : ρ - lam r ≠ 0 := sub_ne_zero.mpr (hρ r).symm
  field_simp

end Eigenbasis

/-! ### Convexity of `t ↦ t / (ρ - t)` and the one-point root -/

/-- Tangent bound: `t / (ρ - t) ≥ θ / (ρ - θ) + ρ (t - θ) / (ρ - θ)^2` for `t, θ < ρ`, `ρ > 0`. -/
theorem resolvent_tangent {ρ θ t : ℝ} (hρ : 0 < ρ) (hθ : θ < ρ) (ht : t < ρ) :
    θ / (ρ - θ) + ρ * (t - θ) / (ρ - θ) ^ 2 ≤ t / (ρ - t) := by
  have h1 : 0 < ρ - θ := by linarith
  have h2 : 0 < ρ - t := by linarith
  rw [div_add_div _ _ h1.ne' (by positivity), div_le_div_iff₀ (by positivity) h2]
  nlinarith [mul_nonneg (mul_nonneg hρ.le (sq_nonneg (t - θ))) h1.le, sq_nonneg (t - θ),
    mul_pos h1 h2]

/-- Chord bound on `[x₂, x₁]` with `x₁ < ρ` and `ρ > 0`. -/
theorem resolvent_chord {ρ x₁ x₂ t : ℝ} (hρ : 0 < ρ) (h12 : x₂ < x₁) (h1ρ : x₁ < ρ) (ht₂ : x₂ ≤ t)
    (ht₁ : t ≤ x₁) :
    t / (ρ - t) ≤ x₂ / (ρ - x₂) + (x₁ / (ρ - x₁) - x₂ / (ρ - x₂)) * (t - x₂) / (x₁ - x₂) := by
  have ha : 0 < ρ - x₁ := by linarith
  have hb : 0 < ρ - x₂ := by linarith
  have hc : 0 < ρ - t := by linarith
  have hd : 0 < x₁ - x₂ := by linarith
  have key : x₂ / (ρ - x₂) + (x₁ / (ρ - x₁) - x₂ / (ρ - x₂)) * (t - x₂) / (x₁ - x₂) -
      t / (ρ - t) = ρ * (t - x₂) * (x₁ - t) / ((ρ - t) * (ρ - x₁) * (ρ - x₂)) := by
    field_simp; ring
  have : 0 ≤ ρ * (t - x₂) * (x₁ - t) / ((ρ - t) * (ρ - x₁) * (ρ - x₂)) :=
    div_nonneg (mul_nonneg (mul_nonneg hρ.le (by linarith)) (by linarith)) (by positivity)
  linarith

/-- The larger root of `λ^2 - (1 + θ + (σ - 1) q) λ + σ θ`, the one-point growth rate. -/
noncomputable def rho1pt (α q σ : ℝ) : ℝ :=
  let θ := (q - α) / (1 - α)
  let B := 1 + θ + (σ - 1) * q
  (B + Real.sqrt (B ^ 2 - 4 * σ * θ)) / 2

/-- A rate `ρ > 1` whose one-point resolvent is at most `1` is at least `rho1pt`. -/
theorem rho1pt_le_of_onePoint_le {α q σ ρ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hq : q < 1)
    (hσ : 1 < σ) (hρ : 1 < ρ) (h : onePoint α ((q - α) / (1 - α)) σ ρ ≤ 1) :
    rho1pt α q σ ≤ ρ := by
  set θ := (q - α) / (1 - α) with hθdef
  have h1α : 0 < 1 - α := by linarith
  have hθ1 : θ < 1 := by rw [hθdef, div_lt_one h1α]; linarith
  have hqθ : q = α + (1 - α) * θ := by rw [hθdef]; field_simp; ring
  set B := 1 + θ + (σ - 1) * q
  have hP : 0 ≤ ρ ^ 2 - B * ρ + σ * θ := by
    have hρ1 : 0 < ρ - 1 := by linarith
    have hρθ : 0 < ρ - θ := by linarith
    unfold onePoint at h
    rw [div_add_div _ _ hρ1.ne' hρθ.ne', mul_div_assoc', div_le_one (by positivity)] at h
    simp only [B]; rw [hqθ]; nlinarith
  have hP1 : 1 ^ 2 - B * 1 + σ * θ < 0 := by
    simp only [B]; rw [hqθ]; nlinarith [mul_pos (by linarith : (0 : ℝ) < σ - 1) hα0]
  have hdisc : 0 ≤ B ^ 2 - 4 * σ * θ := by nlinarith [sq_nonneg (B - 2)]
  set d := Real.sqrt (B ^ 2 - 4 * σ * θ)
  have hd : d ^ 2 = B ^ 2 - 4 * σ * θ := Real.sq_sqrt hdisc
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hfac : ρ ^ 2 - B * ρ + σ * θ = (ρ - (B + d) / 2) * (ρ - (B - d) / 2) := by nlinarith
  have hsmall : (B - d) / 2 < 1 := by
    have : (1 - (B + d) / 2) * (1 - (B - d) / 2) < 0 := by nlinarith
    nlinarith
  show (B + d) / 2 ≤ ρ
  by_contra hlt
  push Not at hlt
  have : (ρ - (B + d) / 2) * (ρ - (B - d) / 2) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (by linarith)
  linarith

/-! ### The two-point resolvent -/

/-- Unscaled two-point resolvent `α/(t-1) + P₁ x₁/(t-x₁) + P₂ x₂/(t-x₂)`. -/
noncomputable def twoPointSum (α P₁ P₂ x₁ x₂ t : ℝ) : ℝ :=
  α / (t - 1) + P₁ * x₁ / (t - x₁) + P₂ * x₂ / (t - x₂)

/-- One term of `twoPointSum` drops by at least `c x / (l (m - x))` times `m - l`. -/
theorem resolvent_term_drop {c x l m : ℝ} (hc : 0 ≤ c) (hl : 0 < l) (hx : x < l) (hlm : l < m) :
    c * x / (l * (m - x)) ≤ c * x / ((l - x) * (m - x)) := by
  have h1 : 0 < l - x := by linarith
  have h2 : 0 < m - x := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : c * x * ((l - x) * (m - x)) - c * x * (l * (m - x)) = -(c * x ^ 2 * (m - x)) := by ring
  nlinarith [mul_nonneg (mul_nonneg hc (sq_nonneg x)) h2.le]

/-- **Strict decrease.** For `1 < l < m`, a nonnegative value at `m` forces a strictly larger
value at `l`. -/
theorem twoPointSum_strict {α P₁ P₂ x₁ x₂ l m : ℝ} (hα : 0 < α) (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (hx₁ : x₁ < 1) (hx₂ : x₂ < 1) (hl : 1 < l) (hlm : l < m)
    (hm : 0 ≤ twoPointSum α P₁ P₂ x₁ x₂ m) :
    twoPointSum α P₁ P₂ x₁ x₂ m < twoPointSum α P₁ P₂ x₁ x₂ l := by
  unfold twoPointSum at *
  have hl0 : 0 < l := by linarith
  have key (c x : ℝ) (hx : x < l) : c * x / (l - x) - c * x / (m - x) =
      (m - l) * (c * x / ((l - x) * (m - x))) := by
    have : l - x ≠ 0 := by linarith
    have : m - x ≠ 0 := by linarith
    field_simp; ring
  have k0 := key α 1 hl
  have k1 := key P₁ x₁ (by linarith)
  have k2 := key P₂ x₂ (by linarith)
  have d1 := resolvent_term_drop hP₁ hl0 (show x₁ < l by linarith) hlm
  have d2 := resolvent_term_drop hP₂ hl0 (show x₂ < l by linarith) hlm
  have h0 : α * 1 / (l * (m - 1)) < α * 1 / ((l - 1) * (m - 1)) := by
    apply div_lt_div_of_pos_left (by linarith) (by nlinarith) (by nlinarith)
  have hsum : 0 ≤ α * 1 / (l * (m - 1)) + P₁ * x₁ / (l * (m - x₁)) + P₂ * x₂ / (l * (m - x₂)) := by
    have e (c x : ℝ) : c * x / (l * (m - x)) = (c * x / (m - x)) / l := by
      rw [div_div, mul_comm l (m - x)]
    rw [e, e, e, ← add_div, ← add_div]
    exact div_nonneg (by simpa using hm) hl0.le
  simp only [mul_one] at k0 h0 hsum
  have hml : 0 < m - l := by linarith
  nlinarith [mul_lt_mul_of_pos_left (show α / (l * (m - 1)) + P₁ * x₁ / (l * (m - x₁)) +
    P₂ * x₂ / (l * (m - x₂)) < α / ((l - 1) * (m - 1)) + P₁ * x₁ / ((l - x₁) * (m - x₁)) +
    P₂ * x₂ / ((l - x₂) * (m - x₂)) by linarith) hml]

/-- Two-point resolvent with Perron weight `α`, atoms `x₁, x₂` of weights `p (1 - α)` and
`(1 - p)(1 - α)`, `p = (θ - x₂)/(x₁ - x₂)`, `θ = (q - α)/(1 - α)`. -/
noncomputable def twoPoint (α q σ x₁ x₂ t : ℝ) : ℝ :=
  let θ := (q - α) / (1 - α)
  let p := (θ - x₂) / (x₁ - x₂)
  (σ - 1) * twoPointSum α (p * (1 - α)) ((1 - p) * (1 - α)) x₁ x₂ t

/-- A rate with two-point resolvent at least `1` lies below every root `> 1`. -/
theorem le_of_twoPoint {α q σ x₁ x₂ ρ ρ₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hσ : 1 < σ)
    (hx : x₂ < x₁) (hx₁ : x₁ < 1) (hp0 : 0 ≤ ((q - α) / (1 - α) - x₂) / (x₁ - x₂))
    (hp1 : ((q - α) / (1 - α) - x₂) / (x₁ - x₂) ≤ 1) (hρ₂ : 1 < ρ₂)
    (h : 1 ≤ twoPoint α q σ x₁ x₂ ρ) (h₂ : twoPoint α q σ x₁ x₂ ρ₂ = 1) : ρ ≤ ρ₂ := by
  unfold twoPoint at h h₂
  set p := ((q - α) / (1 - α) - x₂) / (x₁ - x₂)
  by_contra hlt
  push Not at hlt
  have hσ1 : 0 < σ - 1 := by linarith
  have hm : 0 ≤ twoPointSum α (p * (1 - α)) ((1 - p) * (1 - α)) x₁ x₂ ρ := by
    by_contra hneg; push Not at hneg; nlinarith
  have := twoPointSum_strict hα0 (mul_nonneg hp0 (by linarith))
    (mul_nonneg (by linarith) (by linarith)) hx₁ (by linarith) hρ₂ hlt hm
  nlinarith

/-- For `x < 1 < t`, the term `x/(t - x)` lies in `(-1, 1/(t - 1)]`. -/
theorem term_bounds {x t : ℝ} (hx : x < 1) (ht : 1 < t) :
    -1 < x / (t - x) ∧ x / (t - x) ≤ 1 / (t - 1) := by
  have h1 : 0 < t - x := by linarith
  have h2 : 0 < t - 1 := by linarith
  constructor
  · rw [lt_div_iff₀ h1]; linarith
  · rw [div_le_div_iff₀ h1 h2]; nlinarith

/-- **Unique upper root.** With `x₂ ≤ θ ≤ x₁`, the two-point resolvent equation has exactly one
root above `1`. The resolvent is at least `1` just above `1` and at most `(σ - 1)/(t - 1)`, and at
`1 < l < m` a nonnegative value at `m` forces a strictly larger value at `l`. -/
theorem existsUnique_twoPoint_root {α q σ x₁ x₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hσ : 1 < σ)
    (hx : x₂ < x₁) (hx₁ : x₁ < 1) (hθ₂ : x₂ ≤ (q - α) / (1 - α))
    (hθ₁ : (q - α) / (1 - α) ≤ x₁) :
    ∃! ρ₂ : ℝ, 1 < ρ₂ ∧ twoPoint α q σ x₁ x₂ ρ₂ = 1 := by
  set θ := (q - α) / (1 - α)
  set p := (θ - x₂) / (x₁ - x₂)
  have hd : 0 < x₁ - x₂ := by linarith
  have hp0 : 0 ≤ p := div_nonneg (by linarith) hd.le
  have hp1 : p ≤ 1 := (div_le_one hd).2 (by linarith)
  have hσ1 : 0 < σ - 1 := by linarith
  set P₁ := p * (1 - α)
  set P₂ := (1 - p) * (1 - α)
  have hP₁ : 0 ≤ P₁ := mul_nonneg hp0 (by linarith)
  have hP₂ : 0 ≤ P₂ := mul_nonneg (by linarith) (by linarith)
  have hval (t : ℝ) : twoPoint α q σ x₁ x₂ t = (σ - 1) * twoPointSum α P₁ P₂ x₁ x₂ t := rfl
  refine existsUnique_of_exists_of_unique ?_ fun r s ⟨hr, hr1⟩ ⟨hs, hs1⟩ =>
    le_antisymm (le_of_twoPoint hα0 hα1 hσ hx hx₁ hp0 hp1 hs (hr1 ▸ le_rfl) hs1)
      (le_of_twoPoint hα0 hα1 hσ hx hx₁ hp0 hp1 hr (hs1 ▸ le_rfl) hr1)
  -- Endpoints: `a` close to `1` and `b = σ + 1`.
  set a := 1 + α / (1 / (σ - 1) + 1)
  have hk : 0 < 1 / (σ - 1) + 1 := by positivity
  have ha1 : 1 < a := by simp only [a]; linarith [div_pos hα0 hk]
  have ha2 : a < 2 := by
    have : α / (1 / (σ - 1) + 1) < 1 := by
      rw [div_lt_one hk]; linarith [one_div_pos.2 hσ1]
    simp only [a]; linarith
  set b := σ + 1
  have hab : a ≤ b := by simp only [b]; linarith
  have hcont : ContinuousOn (twoPoint α q σ x₁ x₂) (Set.Icc a b) := by
    have hne (c : ℝ) (hc : c ≤ 1) : ∀ t ∈ Set.Icc a b, t - c ≠ 0 := fun t ht =>
      sub_ne_zero.2 (show c < t by linarith [ht.1]).ne'
    have e : twoPoint α q σ x₁ x₂ = fun t => (σ - 1) * (α / (t - 1) + P₁ * x₁ / (t - x₁) +
        P₂ * x₂ / (t - x₂)) := rfl
    rw [e]
    exact continuousOn_const.mul (((continuousOn_const.div (continuousOn_id.sub continuousOn_const)
      (hne 1 (by linarith))).add (continuousOn_const.div (continuousOn_id.sub continuousOn_const)
      (hne x₁ hx₁.le))).add (continuousOn_const.div (continuousOn_id.sub continuousOn_const)
      (hne x₂ (by linarith))))
  have hfa : 1 ≤ twoPoint α q σ x₁ x₂ a := by
    have e1 := (term_bounds hx₁ ha1).1
    have e2 := (term_bounds (by linarith : x₂ < 1) ha1).1
    have hα' : α / (a - 1) = 1 / (σ - 1) + 1 := by
      simp only [a, add_sub_cancel_left]; field_simp
    have hsum : 1 / (σ - 1) + α ≤ twoPointSum α P₁ P₂ x₁ x₂ a := by
      unfold twoPointSum
      rw [hα', mul_div_assoc, mul_div_assoc]
      nlinarith [mul_le_mul_of_nonneg_left e1.le hP₁, mul_le_mul_of_nonneg_left e2.le hP₂]
    rw [hval]
    have := mul_le_mul_of_nonneg_left hsum hσ1.le
    rw [mul_add, mul_one_div_cancel hσ1.ne'] at this
    nlinarith
  have hfb : twoPoint α q σ x₁ x₂ b ≤ 1 := by
    have hb1 : 1 < b := by simp only [b]; linarith
    have e1 := (term_bounds hx₁ hb1).2
    have e2 := (term_bounds (by linarith : x₂ < 1) hb1).2
    have hsum : twoPointSum α P₁ P₂ x₁ x₂ b ≤ 1 / (b - 1) := by
      unfold twoPointSum
      rw [mul_div_assoc, mul_div_assoc]
      have : α / (b - 1) = α * (1 / (b - 1)) := by ring
      nlinarith [mul_le_mul_of_nonneg_left e1 hP₁, mul_le_mul_of_nonneg_left e2 hP₂]
    rw [hval]
    have hb : b - 1 = σ := by simp only [b]; ring
    rw [hb] at hsum
    calc (σ - 1) * twoPointSum α P₁ P₂ x₁ x₂ b ≤ (σ - 1) * (1 / σ) :=
          mul_le_mul_of_nonneg_left hsum hσ1.le
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by linarith)]; linarith
  obtain ⟨c, hc, hc1⟩ := intermediate_value_Icc' hab hcont ⟨hfb, hfa⟩
  exact ⟨c, by linarith [hc.1], hc1⟩

/-! ### The symmetrized kernel -/

/-- Detailed balance `π i K i j = π j K j i`. -/
def Reversible (K : Matrix ι ι ℝ) (π : ι → ℝ) : Prop := ∀ i j, π i * K i j = π j * K j i

/-- The symmetrization `S i j = √(π i) K i j / √(π j)`. -/
noncomputable def symKernel (K : Matrix ι ι ℝ) (π : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => Real.sqrt (π i) * K i j / Real.sqrt (π j)

omit [Fintype ι] [DecidableEq ι] in
theorem symKernel_symm {K : Matrix ι ι ℝ} {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (hrev : Reversible K π) (i j : ι) : symKernel K π i j = symKernel K π j i := by
  unfold symKernel
  have hi := Real.sqrt_pos.mpr (hπ i)
  have hj := Real.sqrt_pos.mpr (hπ j)
  rw [div_eq_div_iff hj.ne' hi.ne']
  have e1 : Real.sqrt (π i) * K i j * Real.sqrt (π i) = π i * K i j := by
    linear_combination K i j * Real.mul_self_sqrt (hπ i).le
  have e2 : Real.sqrt (π j) * K j i * Real.sqrt (π j) = π j * K j i := by
    linear_combination K j i * Real.mul_self_sqrt (hπ j).le
  rw [e1, e2]; exact hrev i j

omit [Fintype ι] [DecidableEq ι] in
theorem symKernel_mul_symm {K : Matrix ι ι ℝ} {π : ι → ℝ} (hπ : ∀ i, 0 < π i) (i j : ι) :
    symKernel K π i j * symKernel K π j i = K i j * K j i := by
  unfold symKernel
  have hi := Real.sqrt_pos.mpr (hπ i)
  have hj := Real.sqrt_pos.mpr (hπ j)
  field_simp

omit [Fintype ι] [DecidableEq ι] in
theorem symKernel_diag {K : Matrix ι ι ℝ} {π : ι → ℝ} (hπ : ∀ i, 0 < π i) (a : ι) :
    symKernel K π a a = K a a := by
  unfold symKernel
  have := Real.sqrt_pos.mpr (hπ a)
  field_simp

omit [DecidableEq ι] in
/-- `√π` is a fixed vector of the symmetrization. -/
theorem symKernel_perron {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : StationaryKernel K π) :
    symKernel K π *ᵥ (fun i => Real.sqrt (π i)) = fun i => Real.sqrt (π i) := by
  funext i
  simp only [mulVec, dotProduct, symKernel]
  have h (j : ι) : Real.sqrt (π i) * K i j / Real.sqrt (π j) * Real.sqrt (π j) =
      Real.sqrt (π i) * K i j := by
    have := Real.sqrt_pos.mpr (hK.law_pos j)
    field_simp
  simp only [h, ← mul_sum, hK.row_sum i, mul_one]

omit [DecidableEq ι] in
/-- Every unit eigenvector of the symmetrization of a reversible stochastic kernel has
eigenvalue at most `1`. -/
theorem symKernel_eig_le_one {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : StationaryKernel K π)
    (hrev : Reversible K π) {w : ι → ℝ} {l : ℝ} (hw1 : ∑ i, w i ^ 2 = 1)
    (hw : symKernel K π *ᵥ w = l • w) : l ≤ 1 := by
  set S := symKernel K π
  have hl : l = ∑ i, ∑ j, w i * S i j * w j := by
    have : ∑ i, w i * (S *ᵥ w) i = l := by
      rw [hw]; simp only [Pi.smul_apply, smul_eq_mul]
      calc ∑ x, w x * (l * w x) = l * ∑ x, w x ^ 2 := by
            rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
        _ = l := by rw [hw1, mul_one]
    rw [← this]
    exact sum_congr rfl fun i _ => by simp only [mulVec, dotProduct, mul_sum, mul_assoc]
  have hterm (i j : ι) : w i * S i j * w j ≤ (K i j * w i ^ 2 + K j i * w j ^ 2) / 2 := by
    have hsq : (w i * S i j * w j) ^ 2 = (K i j * w i ^ 2) * (K j i * w j ^ 2) := by
      have h1 := symKernel_mul_symm (K := K) hK.law_pos i j
      rw [symKernel_symm hK.law_pos hrev j i] at h1
      have : (w i * S i j * w j) ^ 2 = w i ^ 2 * w j ^ 2 * (S i j * S i j) := by ring
      rw [this, h1]; ring
    have hA : 0 ≤ K i j * w i ^ 2 := mul_nonneg (hK.nonneg i j) (sq_nonneg _)
    have hB : 0 ≤ K j i * w j ^ 2 := mul_nonneg (hK.nonneg j i) (sq_nonneg _)
    nlinarith [sq_nonneg (K i j * w i ^ 2 - K j i * w j ^ 2)]
  have hsum : ∑ i, ∑ j, (K i j * w i ^ 2 + K j i * w j ^ 2) / 2 = 1 := by
    simp only [add_div, sum_add_distrib]
    have hrow (i : ι) : ∑ j, K i j * w i ^ 2 / 2 = w i ^ 2 / 2 := by
      rw [← Finset.sum_div, ← sum_mul, hK.row_sum, one_mul]
    have h1 : ∑ i, ∑ j, K i j * w i ^ 2 / 2 = 1 / 2 := by
      rw [sum_congr rfl fun i _ => hrow i, ← Finset.sum_div, hw1]
    have h2 : ∑ i, ∑ j, K j i * w j ^ 2 / 2 = 1 / 2 := by
      rw [sum_comm, sum_congr rfl fun j _ => hrow j, ← Finset.sum_div, hw1]
    rw [h1, h2]; norm_num
  rw [hl, ← hsum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => hterm i j

/-! ### Mass of the eigenvalue `1` at the master type -/

section Mass

variable {R : Type*} [Fintype R] {S : Matrix ι ι ℝ} {u : R → ι → ℝ} {lam : R → ℝ}

omit [DecidableEq ι] [Fintype R] in
/-- Coordinates of a fixed vector vanish off the eigenvalue `1`. -/
theorem coord_fixed_eq_zero (hS : ∀ i j, S i j = S j i) (heig : ∀ r, S *ᵥ u r = lam r • u r)
    {v : ι → ℝ} (hv : S *ᵥ v = v) {r : R} (hr : lam r ≠ 1) : ∑ i, u r i * v i = 0 := by
  have h := inner_symm_eig hS (heig r) v
  have h2 : ∑ i, u r i * ∑ j, S i j * v j = ∑ i, u r i * v i := by
    refine sum_congr rfl fun i _ => ?_
    have := congrFun hv i
    simp only [mulVec, dotProduct] at this
    rw [this]
  rw [h2] at h
  have : (lam r - 1) * ∑ i, u r i * v i = 0 := by linarith
  rcases mul_eq_zero.mp this with h' | h'
  · exact absurd (sub_eq_zero.mp h') hr
  · exact h'

omit [DecidableEq ι] in
/-- Cauchy–Schwarz against a unit fixed vector: its squared coordinate at `a` is at most the
mass of the eigenvalue `1` at `a`. -/
theorem fixed_sq_le_mass (hexp : Expands u) (hS : ∀ i j, S i j = S j i)
    (heig : ∀ r, S *ᵥ u r = lam r • u r) {v : ι → ℝ} (hv : S *ᵥ v = v)
    (hv1 : ∑ i, v i ^ 2 = 1) (a : ι) :
    v a ^ 2 ≤ ∑ r, (if lam r = 1 then u r a ^ 2 else 0) := by
  set d : R → ℝ := fun r => ∑ i, u r i * v i
  have hpars : ∑ r, d r ^ 2 = 1 := by
    rw [← hv1]
    calc ∑ r, d r ^ 2 = ∑ r, d r * ∑ i, u r i * v i := sum_congr rfl fun r _ => by ring
      _ = ∑ i, v i * ∑ r, d r * u r i := by
          simp_rw [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun i _ =>
            sum_congr rfl fun r _ => by ring
      _ = ∑ i, v i ^ 2 := sum_congr rfl fun i _ => by rw [← hexp v i]; ring
  have hva : v a = ∑ r, d r * (if lam r = 1 then u r a else 0) := by
    rw [hexp v a]
    refine sum_congr rfl fun r _ => ?_
    split_ifs with h
    · rfl
    · simp [d, coord_fixed_eq_zero hS heig hv h]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ d (fun r => if lam r = 1 then u r a else 0)
  rw [← hva, hpars, one_mul] at hcs
  refine hcs.trans (le_of_eq (sum_congr rfl fun r _ => ?_))
  split_ifs <;> simp

omit [DecidableEq ι] in
/-- If `1` is a simple eigenvalue, carried by `u r₀` of unit norm, then the weight of `u r₀` at
`a` equals the squared coordinate of the unit fixed vector. -/
theorem perron_weight_eq (hexp : Expands u) (hS : ∀ i j, S i j = S j i)
    (heig : ∀ r, S *ᵥ u r = lam r • u r) {v : ι → ℝ} (hv : S *ᵥ v = v)
    (hv1 : ∑ i, v i ^ 2 = 1) {r₀ : R} (hu1 : ∑ i, u r₀ i ^ 2 = 1)
    (hsimple : ∀ r, r ≠ r₀ → lam r ≠ 1) (a : ι) : u r₀ a ^ 2 = v a ^ 2 := by
  classical
  set d := ∑ i, u r₀ i * v i
  have hvi (i : ι) : v i = d * u r₀ i := by
    rw [hexp v i, Finset.sum_eq_single r₀ (fun r _ hr => by
      rw [coord_fixed_eq_zero hS heig hv (hsimple r hr), zero_mul]) (by simp)]
  have hd : d ^ 2 = 1 := by
    rw [← hv1]
    simp_rw [hvi, mul_pow, ← mul_sum, hu1, mul_one]
  rw [hvi a, mul_pow, hd, one_mul]

end Mass

/-! ### Spectral data of the symmetrized kernel -/

omit [Fintype ι] [DecidableEq ι] in
theorem symKernel_isHermitian {K : Matrix ι ι ℝ} {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (hrev : Reversible K π) : (symKernel K π).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by simp [symKernel_symm hπ hrev j i]

theorem eigenbasis_expands {S : Matrix ι ι ℝ} (hS : S.IsHermitian) :
    Expands fun r => ⇑(hS.eigenvectorBasis r) := by
  intro y i
  have h := hS.eigenvectorBasis.sum_repr' (WithLp.toLp 2 y)
  have h2 := congrArg (fun z : EuclideanSpace ℝ ι => z i) h
  simp only at h2
  rw [← h2]
  simp [PiLp.inner_apply, mul_comm]

theorem eigenbasis_unit {S : Matrix ι ι ℝ} (hS : S.IsHermitian) (r : ι) :
    ∑ i, hS.eigenvectorBasis r i ^ 2 = 1 := by
  have h := hS.eigenvectorBasis.orthonormal.1 r
  rw [EuclideanSpace.norm_eq] at h
  have := (Real.sqrt_eq_one).mp h
  simpa [Real.norm_eq_abs, sq_abs] using this

theorem eigenbasis_mulVec {S : Matrix ι ι ℝ} (hS : S.IsHermitian) (r : ι) :
    S *ᵥ ⇑(hS.eigenvectorBasis r) = hS.eigenvalues r • ⇑(hS.eigenvectorBasis r) :=
  hS.mulVec_eigenvectorBasis r

/-- The symmetrized form of the eigen equation `K (w ∘ v) = ρ v` for sharp-peak fitness. -/
theorem symKernel_peak_eq {K : Matrix ι ι ℝ} {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {a : ι}
    {σ ρ : ℝ} {v : ι → ℝ} (heig : (K * diagonal (peakFitness a σ)) *ᵥ v = ρ • v) (i : ι) :
    ρ * (Real.sqrt (π i) * v i) = ∑ j, symKernel K π i j * (Real.sqrt (π j) * v j) +
      (σ - 1) * Real.sqrt (π a) * v a * symKernel K π i a := by
  have h := congrFun heig i
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply,
    diagonal_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, peakFitness] at h
  have hs (j : ι) : symKernel K π i j * (Real.sqrt (π j) * v j) =
      Real.sqrt (π i) * (K i j * v j) := by
    unfold symKernel; have := Real.sqrt_pos.mpr (hπ j); field_simp
  have ha : (σ - 1) * Real.sqrt (π a) * v a * symKernel K π i a =
      Real.sqrt (π i) * ((σ - 1) * K i a * v a) := by
    unfold symKernel; have := Real.sqrt_pos.mpr (hπ a); field_simp
  simp only [hs, ha, ← mul_sum, ← mul_add]
  have h' : ∑ j, K i j * v j + (σ - 1) * K i a * v a = ρ * v i := by
    rw [← h, show ∑ j, K i j * v j + (σ - 1) * K i a * v a =
        ∑ j, (K i j * v j + if j = a then (σ - 1) * K i a * v a else 0) by
      rw [sum_add_distrib, sum_ite_eq']; simp]
    refine sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · subst hj; ring
    · ring
  rw [h']; ring

/-! ### The sandwich -/

/-- Let `K` be reversible and stochastic with stationary law `π`, `α = π a < 1`,
`q = K a a < 1`, and `σ > 1`. Suppose `ρ > 1` is an eigenvalue of `K * diagonal w`, for
sharp-peak fitness `w`, with an eigenvector positive at `a`. Let `μ r` be the squared `a`-th
coordinate of the `r`-th eigenvector of the symmetrization `S` and `λ r` its eigenvalue. Then:
* `μ` is a probability law with mean `q`, and every `λ r ≤ 1`;
* the resolvent identity `(σ - 1) ∑ r, μ r λ r / (ρ - λ r) = 1` holds;
* `rho1pt ≤ ρ` (Jensen);
* if `λ r₀ = 1` and every other `λ r` lies in `[x₂, x₁]` with `x₂ < x₁ < 1`, then the two-point
  resolvent at `ρ` is at least `1`, the two-point equation has exactly one root `ρ₂ > 1`, and
  `ρ ≤ ρ₂` (chord). -/
theorem peak_resolvent_sandwich {K : Matrix ι ι ℝ} {π : ι → ℝ} {a : ι} {σ ρ : ℝ} {v : ι → ℝ}
    (hK : StationaryKernel K π) (hrev : Reversible K π) (hα : π a < 1) (hq : K a a < 1)
    (hσ : 1 < σ) (hρ : 1 < ρ) (hv : 0 < v a)
    (heig : (K * diagonal (peakFitness a σ)) *ᵥ v = ρ • v) :
    let hS := symKernel_isHermitian hK.law_pos hrev
    (∑ r, hS.eigenvectorBasis r a ^ 2 = 1 ∧
      ∑ r, hS.eigenvectorBasis r a ^ 2 * hS.eigenvalues r = K a a ∧ ∀ r, hS.eigenvalues r ≤ 1) ∧
    (σ - 1) * ∑ r, hS.eigenvectorBasis r a ^ 2 * (hS.eigenvalues r / (ρ - hS.eigenvalues r)) = 1 ∧
    rho1pt (π a) (K a a) σ ≤ ρ ∧
    ∀ (x₁ x₂ : ℝ) (r₀ : ι), x₂ < x₁ → x₁ < 1 → hS.eigenvalues r₀ = 1 →
      (∀ r, r ≠ r₀ → x₂ ≤ hS.eigenvalues r ∧ hS.eigenvalues r ≤ x₁) →
      1 ≤ twoPoint (π a) (K a a) σ x₁ x₂ ρ ∧
      (∃! ρ₂, 1 < ρ₂ ∧ twoPoint (π a) (K a a) σ x₁ x₂ ρ₂ = 1) ∧
      ∀ ρ₂, 1 < ρ₂ → twoPoint (π a) (K a a) σ x₁ x₂ ρ₂ = 1 → ρ ≤ ρ₂ := by
  intro hS
  set S := symKernel K π
  set u : ι → ι → ℝ := fun r => ⇑(hS.eigenvectorBasis r)
  set lam := hS.eigenvalues
  set μ : ι → ℝ := fun r => u r a ^ 2 with hμdef
  set α := π a
  set q := K a a
  have hα0 : 0 < α := hK.law_pos a
  have hexp : Expands u := eigenbasis_expands hS
  have hsym : ∀ i j, S i j = S j i := symKernel_symm hK.law_pos hrev
  have heig' : ∀ r, S *ᵥ u r = lam r • u r := eigenbasis_mulVec hS
  have hunit : ∀ r, ∑ i, u r i ^ 2 = 1 := eigenbasis_unit hS
  have hle1 : ∀ r, lam r ≤ 1 := fun r => symKernel_eig_le_one hK hrev (hunit r) (heig' r)
  have hμsum : ∑ r, μ r = 1 := expands_weights_sum hexp a
  have hμmean : ∑ r, μ r * lam r = q := by
    rw [expands_diag hexp hsym heig' a]; exact symKernel_diag hK.law_pos a
  have hμ0 : ∀ r, 0 ≤ μ r := fun r => sq_nonneg _
  -- Resolvent identity.
  have hsqa : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
  have hres : (σ - 1) * ∑ r, μ r * (lam r / (ρ - lam r)) = 1 := by
    have h := expands_resolvent hexp hsym heig' (y := fun i => Real.sqrt (π i) * v i)
      (κ := (σ - 1) * Real.sqrt α * v a) (a := a)
      (fun i => symKernel_peak_eq hK.law_pos heig i)
      (fun r => (lt_of_le_of_lt (hle1 r) hρ).ne)
    have hy : 0 < Real.sqrt α * v a := mul_pos hsqa hv
    have : Real.sqrt α * v a * 1 =
        Real.sqrt α * v a * ((σ - 1) * ∑ r, μ r * (lam r / (ρ - lam r))) := by
      rw [mul_one]; convert h using 1; ring
    exact (mul_left_cancel₀ hy.ne' this).symm
  have hρ0 : 0 < ρ := by linarith
  set φ : ℝ → ℝ := fun t => t / (ρ - t)
  have h1α : 0 < 1 - α := by linarith
  set θ := (q - α) / (1 - α) with hθdef
  have hqθ : q = α + (1 - α) * θ := by rw [hθdef]; field_simp; ring
  have hθ1 : θ < 1 := by rw [hθdef, div_lt_one h1α]; linarith
  refine ⟨⟨hμsum, hμmean, hle1⟩, hres, ?_, ?_⟩
  · -- Jensen through the tangent at `θ`, keeping the mass at `1`.
    set c := ρ / (ρ - θ) ^ 2
    set g : ℝ → ℝ := fun t => φ t - φ θ - c * (t - θ)
    have hg : ∀ r, 0 ≤ g (lam r) := fun r => by
      have := resolvent_tangent hρ0 (by linarith : θ < ρ) (lt_of_le_of_lt (hle1 r) hρ)
      have hc : c * (lam r - θ) = ρ * (lam r - θ) / (ρ - θ) ^ 2 := by simp only [c]; ring
      simp only [g, φ]; linarith
    have hg1 : 0 ≤ g 1 := by
      have := resolvent_tangent hρ0 (by linarith : θ < ρ) hρ
      have hc : c * (1 - θ) = ρ * (1 - θ) / (ρ - θ) ^ 2 := by simp only [c]; ring
      simp only [g, φ]; linarith
    set m₁ := ∑ r, (if lam r = 1 then μ r else 0)
    have hm₁ : α ≤ m₁ := by
      have h := fixed_sq_le_mass hexp hsym heig' (symKernel_perron hK)
        (by simp_rw [Real.sq_sqrt (hK.law_pos _).le]; exact hK.law_sum) a
      rwa [Real.sq_sqrt hα0.le] at h
    have hsumg : α * g 1 ≤ ∑ r, μ r * g (lam r) := by
      calc α * g 1 ≤ m₁ * g 1 := mul_le_mul_of_nonneg_right hm₁ hg1
        _ = ∑ r, (if lam r = 1 then μ r * g (lam r) else 0) := by
            rw [sum_mul]; refine sum_congr rfl fun r _ => ?_
            split_ifs with h
            · rw [h]
            · simp
        _ ≤ ∑ r, μ r * g (lam r) := sum_le_sum fun r _ => by
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (hμ0 r) (hg r)
    have hexpand : ∑ r, μ r * g (lam r) = ∑ r, μ r * φ (lam r) - φ θ - c * (q - θ) := by
      have hterm (r : ι) : μ r * g (lam r) =
          μ r * φ (lam r) - φ θ * μ r - c * (μ r * lam r) + c * θ * μ r := by
        simp only [g]; ring
      rw [sum_congr rfl fun r _ => hterm r]
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hμsum, hμmean]
      ring
    have hφsum : ∑ r, μ r * φ (lam r) = ∑ r, μ r * (lam r / (ρ - lam r)) := rfl
    have hqt : q - θ = α * (1 - θ) := by rw [hqθ]; ring
    have hle : α * φ 1 + (1 - α) * φ θ ≤ ∑ r, μ r * φ (lam r) := by
      have h := hsumg
      rw [hexpand, hqt] at h
      have hg1 : g 1 = φ 1 - φ θ - c * (1 - θ) := rfl
      rw [hg1] at h
      linarith
    have hone : onePoint α θ σ ρ ≤ 1 := by
      have h1 : α / (ρ - 1) = α * φ 1 := by simp only [φ]; ring
      have h2 : (1 - α) * θ / (ρ - θ) = (1 - α) * φ θ := by simp only [φ]; ring
      calc onePoint α θ σ ρ = (σ - 1) * (α * φ 1 + (1 - α) * φ θ) := by
            unfold onePoint; rw [h1, h2]
        _ ≤ (σ - 1) * ∑ r, μ r * φ (lam r) := mul_le_mul_of_nonneg_left hle (by linarith)
        _ = 1 := hres
    exact rho1pt_le_of_onePoint_le hα0 hα hq hσ hρ hone
  · -- Chord bound on `[x₂, x₁]`.
    intro x₁ x₂ r₀ h12 hx₁ hr₀ hrange
    have hsimple : ∀ r, r ≠ r₀ → lam r ≠ 1 := fun r hr h =>
      by have := (hrange r hr).2; linarith
    have hμr₀ : μ r₀ = α := by
      have h := perron_weight_eq hexp hsym heig' (symKernel_perron hK)
        (by simp_rw [Real.sq_sqrt (hK.law_pos _).le]; exact hK.law_sum) (hunit r₀) hsimple a
      rw [Real.sq_sqrt hα0.le] at h
      exact h
    have hsplit (f : ι → ℝ) : ∑ r, f r = f r₀ + ∑ r ∈ univ.erase r₀, f r :=
      (add_sum_erase _ _ (mem_univ r₀)).symm
    have hrest_sum : ∑ r ∈ univ.erase r₀, μ r = 1 - α := by
      have := hsplit μ; rw [hμsum, hμr₀] at this; linarith
    have hrest_mean : ∑ r ∈ univ.erase r₀, μ r * lam r = (1 - α) * θ := by
      have := hsplit (fun r => μ r * lam r)
      rw [hμmean, hμr₀, hr₀] at this; linarith
    set D := x₁ / (ρ - x₁) - x₂ / (ρ - x₂)
    have hchord : ∑ r ∈ univ.erase r₀, μ r * φ (lam r) ≤
        ∑ r ∈ univ.erase r₀, μ r * (x₂ / (ρ - x₂) + D * (lam r - x₂) / (x₁ - x₂)) :=
      sum_le_sum fun r hr => mul_le_mul_of_nonneg_left
        (resolvent_chord hρ0 h12 (by linarith) (hrange r (ne_of_mem_erase hr)).1
          (hrange r (ne_of_mem_erase hr)).2) (hμ0 r)
    have hd : 0 < x₁ - x₂ := by linarith
    have hrhs : ∑ r ∈ univ.erase r₀, μ r * (x₂ / (ρ - x₂) + D * (lam r - x₂) / (x₁ - x₂)) =
        (1 - α) * x₂ / (ρ - x₂) + D * ((1 - α) * θ - x₂ * (1 - α)) / (x₁ - x₂) := by
      have hterm (r : ι) : μ r * (x₂ / (ρ - x₂) + D * (lam r - x₂) / (x₁ - x₂)) =
          x₂ / (ρ - x₂) * μ r + D / (x₁ - x₂) * (μ r * lam r) - D * x₂ / (x₁ - x₂) * μ r := by
        ring
      rw [sum_congr rfl fun r _ => hterm r]
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hrest_sum, hrest_mean]
      ring
    have htotal : ∑ r, μ r * φ (lam r) = α / (ρ - 1) + ∑ r ∈ univ.erase r₀, μ r * φ (lam r) := by
      rw [hsplit (fun r => μ r * φ (lam r)), hμr₀, hr₀]; simp only [φ]; ring
    have hθlo : x₂ ≤ θ := by
      have : x₂ * (1 - α) ≤ (1 - α) * θ := by
        rw [← hrest_mean, ← hrest_sum, mul_sum]
        exact sum_le_sum fun r hr => by
          have := (hrange r (ne_of_mem_erase hr)).1; nlinarith [hμ0 r]
      nlinarith
    have hθhi : θ ≤ x₁ := by
      have : (1 - α) * θ ≤ x₁ * (1 - α) := by
        rw [← hrest_mean, ← hrest_sum, mul_sum]
        exact sum_le_sum fun r hr => by
          have := (hrange r (ne_of_mem_erase hr)).2; nlinarith [hμ0 r]
      nlinarith
    have hp0 : 0 ≤ (θ - x₂) / (x₁ - x₂) := div_nonneg (by linarith) hd.le
    have hp1 : (θ - x₂) / (x₁ - x₂) ≤ 1 := (div_le_one hd).mpr (by linarith)
    have hle2 : ∑ r, μ r * φ (lam r) ≤ twoPointSum α ((θ - x₂) / (x₁ - x₂) * (1 - α))
        ((1 - (θ - x₂) / (x₁ - x₂)) * (1 - α)) x₁ x₂ ρ := by
      rw [htotal]
      unfold twoPointSum
      have key : (1 - α) * x₂ / (ρ - x₂) + D * ((1 - α) * θ - x₂ * (1 - α)) / (x₁ - x₂) =
          (θ - x₂) / (x₁ - x₂) * (1 - α) * x₁ / (ρ - x₁) +
            (1 - (θ - x₂) / (x₁ - x₂)) * (1 - α) * x₂ / (ρ - x₂) := by
        have : ρ - x₁ ≠ 0 := by linarith
        have : ρ - x₂ ≠ 0 := by linarith
        simp only [D]; field_simp; ring
      linarith [hchord, hrhs, key]
    have htwo : 1 ≤ twoPoint α q σ x₁ x₂ ρ := by
      show 1 ≤ (σ - 1) * twoPointSum α ((θ - x₂) / (x₁ - x₂) * (1 - α))
        ((1 - (θ - x₂) / (x₁ - x₂)) * (1 - α)) x₁ x₂ ρ
      calc (1 : ℝ) = (σ - 1) * ∑ r, μ r * φ (lam r) := hres.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hle2 (by linarith)
    exact ⟨htwo, existsUnique_twoPoint_root hα0 hα hσ h12 hx₁ hθlo hθhi,
      fun ρ₂ hρ₂ h₂ => le_of_twoPoint hα0 hα hσ h12 hx₁ hp0 hp1 hρ₂ htwo h₂⟩

/-- **Master frequency.** A left eigenvector `x` of `diagonal w * K`, normalized to sum one, has
master frequency `x a = (ρ - 1)/(σ - 1)`. -/
theorem master_frequency {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : StationaryKernel K π) {a : ι}
    {σ ρ : ℝ} (hσ : 1 < σ) {x : ι → ℝ} (hx : x ᵥ* (diagonal (peakFitness a σ) * K) = ρ • x)
    (hx1 : ∑ i, x i = 1) : x a = (ρ - 1) / (σ - 1) := by
  have h : ∑ j, (x ᵥ* (diagonal (peakFitness a σ) * K)) j = ρ := by
    rw [hx]; simp [← mul_sum, hx1]
  simp only [vecMul, dotProduct, Matrix.mul_apply, diagonal_apply, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true] at h
  rw [sum_comm] at h
  simp_rw [← mul_sum, hK.row_sum, mul_one, peakFitness] at h
  rw [eq_div_iff (by linarith), ← h]
  rw [show ∑ i, x i * (if i = a then σ else 1) = ∑ i, (x i + if i = a then (σ - 1) * x a else 0)
    from sum_congr rfl fun i _ => by split_ifs with hi <;> [subst hi; skip] <;> ring]
  rw [sum_add_distrib, sum_ite_eq']
  simp only [mem_univ, ite_true, hx1]; ring

/-- **Attainment.** The two-state kernel attains the one-point bound: `rho1pt` is an eigenvalue
of `twoState α q * diagonal w` with a positive eigenvector. -/
theorem two_state_attains {α q σ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hq1 : q < 1) (hσ : 1 < σ) :
    ∃ v : Fin 2 → ℝ, (∀ i, 0 < v i) ∧
      (twoState α q * diagonal (peakFitness 0 σ)) *ᵥ v = rho1pt α q σ • v := by
  have h1α : 0 < 1 - α := by linarith
  set θ := (q - α) / (1 - α) with hθdef
  set r := α * (1 - q) / (1 - α) with hrdef
  have hr : 0 < r := div_pos (mul_pos hα0 (by linarith)) h1α
  have hqr : θ = q - r := by rw [hθdef, hrdef]; field_simp; ring
  set B := 1 + θ + (σ - 1) * q
  set d := Real.sqrt (B ^ 2 - 4 * σ * θ)
  have hP1 : 1 - B + σ * θ < 0 := by
    have hθ1 : θ < 1 := by rw [hθdef, div_lt_one h1α]; linarith
    have hqθ : q = α + (1 - α) * θ := by rw [hθdef]; field_simp; ring
    simp only [B]; rw [hqθ]; nlinarith [mul_pos (by linarith : (0 : ℝ) < σ - 1) hα0]
  have hdisc : 0 ≤ B ^ 2 - 4 * σ * θ := by nlinarith [sq_nonneg (B - 2)]
  have hd : d ^ 2 = B ^ 2 - 4 * σ * θ := Real.sq_sqrt hdisc
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hρdef : rho1pt α q σ = (B + d) / 2 := rfl
  set ρ := (B + d) / 2
  have hPρ : ρ ^ 2 - B * ρ + σ * θ = 0 := by simp only [ρ]; nlinarith
  have hσq : σ * q < ρ := by
    have hP : (σ * q) ^ 2 - B * (σ * q) + σ * θ < 0 := by
      have : (σ * q) ^ 2 - B * (σ * q) + σ * θ = -(σ * (1 - q) * r) := by
        simp only [B]; rw [hqr]; ring
      rw [this]; have : 0 < σ * (1 - q) * r := by positivity
      linarith
    have hfac : (σ * q) ^ 2 - B * (σ * q) + σ * θ =
        (σ * q - (B + d) / 2) * (σ * q - (B - d) / 2) := by linear_combination (1 / 4 : ℝ) * hd
    by_contra hle
    push Not at hle
    have h1 : 0 ≤ σ * q - (B + d) / 2 := by simp only [ρ] at hle; linarith
    have h2 : 0 ≤ σ * q - (B - d) / 2 := by linarith
    nlinarith [mul_nonneg h1 h2]
  refine ⟨![1 - q, ρ - σ * q], fun i => ?_, ?_⟩
  · fin_cases i <;> simp <;> linarith
  · rw [hρdef]
    ext i
    fin_cases i <;>
      simp [twoState, peakFitness, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
        Matrix.diagonal_apply, ← hrdef]
    · ring
    · have : r = q - θ := by linarith
      rw [this]; simp only [B] at hPρ; linear_combination (-1 : ℝ) * hPρ

/-- For `ρ > 1`, the one-point resolvent equals `1` exactly at `rho1pt`. -/
theorem onePoint_eq_one_iff {α q σ ρ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hq : q < 1)
    (hσ : 1 < σ) (hρ : 1 < ρ) :
    onePoint α ((q - α) / (1 - α)) σ ρ = 1 ↔ ρ = rho1pt α q σ := by
  set θ := (q - α) / (1 - α) with hθdef
  have h1α : 0 < 1 - α := by linarith
  have hθ1 : θ < 1 := by rw [hθdef, div_lt_one h1α]; linarith
  have hqθ : q = α + (1 - α) * θ := by rw [hθdef]; field_simp; ring
  set B := 1 + θ + (σ - 1) * q
  have hρ1 : 0 < ρ - 1 := by linarith
  have hρθ : 0 < ρ - θ := by linarith
  have hP : onePoint α θ σ ρ = 1 ↔ ρ ^ 2 - B * ρ + σ * θ = 0 := by
    unfold onePoint
    rw [div_add_div _ _ hρ1.ne' hρθ.ne', mul_div_assoc', div_eq_one_iff_eq (by positivity)]
    simp only [B]; rw [hqθ]
    constructor <;> intro h <;> linarith
  have hP1 : 1 ^ 2 - B * 1 + σ * θ < 0 := by
    simp only [B]; rw [hqθ]; nlinarith [mul_pos (by linarith : (0 : ℝ) < σ - 1) hα0]
  have hdisc : 0 ≤ B ^ 2 - 4 * σ * θ := by nlinarith [sq_nonneg (B - 2)]
  set d := Real.sqrt (B ^ 2 - 4 * σ * θ)
  have hd : d ^ 2 = B ^ 2 - 4 * σ * θ := Real.sq_sqrt hdisc
  have hfac (t : ℝ) : t ^ 2 - B * t + σ * θ = (t - (B + d) / 2) * (t - (B - d) / 2) := by
    linear_combination (1 / 4 : ℝ) * hd
  have hsmall : (B - d) / 2 < 1 := by
    have h := hfac 1
    have hd0 : 0 ≤ d := Real.sqrt_nonneg _
    nlinarith
  rw [hP, hfac, mul_eq_zero]
  show _ ↔ ρ = (B + d) / 2
  constructor
  · rintro (h | h)
    · linarith
    · linarith
  · intro h; left; linarith

section Gap

variable {R : Type*} [Fintype R] {S : Matrix ι ι ℝ} {u : R → ι → ℝ} {lam : R → ℝ}

omit [DecidableEq ι] in
/-- **Jensen gap as a sum of squares.** With `μ r = (u r a)^2`, unit fixed vector `v`,
`d r = ⟨u r, v⟩` and mean `∑ μ λ = v a ^ 2 + (1 - v a ^ 2) θ`, the gap between `∑ μ λ/(ρ - λ)` and
its one-point value is `∑ ρ ((λ - θ) u r a - (1 - θ) v a d r)^2 / ((ρ - θ)^2 (ρ - λ))`. -/
theorem jensen_gap_sq (hexp : Expands u) (hS : ∀ i j, S i j = S j i)
    (heig : ∀ r, S *ᵥ u r = lam r • u r) {v : ι → ℝ} (hv : S *ᵥ v = v)
    (hv1 : ∑ i, v i ^ 2 = 1) (a : ι) {ρ θ : ℝ} (hρ : ∀ r, lam r < ρ) (hθ : θ < ρ)
    (h1ρ : 1 < ρ) (hmean : ∑ r, u r a ^ 2 * lam r = v a ^ 2 + (1 - v a ^ 2) * θ) :
    ∑ r, u r a ^ 2 * (lam r / (ρ - lam r)) -
        (v a ^ 2 * (1 / (ρ - 1)) + (1 - v a ^ 2) * (θ / (ρ - θ))) =
      ∑ r, ρ / ((ρ - θ) ^ 2 * (ρ - lam r)) *
        ((lam r - θ) * u r a - (1 - θ) * v a * ∑ i, u r i * v i) ^ 2 := by
  classical
  set d : R → ℝ := fun r => ∑ i, u r i * v i
  set c := ρ / (ρ - θ) ^ 2
  set g1 := 1 / (ρ - 1) - θ / (ρ - θ) - c * (1 - θ)
  have hθ' : ρ - θ ≠ 0 := by linarith
  have h1' : ρ - 1 ≠ 0 := by linarith
  have hterm (r : R) :
      ρ / ((ρ - θ) ^ 2 * (ρ - lam r)) * ((lam r - θ) * u r a - (1 - θ) * v a * d r) ^ 2 =
      u r a ^ 2 * (lam r / (ρ - lam r)) - θ / (ρ - θ) * u r a ^ 2 - c * (u r a ^ 2 * lam r) +
        c * θ * u r a ^ 2 - 2 * v a * g1 * (d r * u r a) + v a ^ 2 * g1 * d r ^ 2 := by
    have hl : ρ - lam r ≠ 0 := (sub_pos.2 (hρ r)).ne'
    by_cases h1 : lam r = 1
    · simp only [c, g1]; rw [h1]; field_simp; ring
    · have hd : d r = 0 := coord_fixed_eq_zero hS heig hv h1
      rw [hd]; simp only [c, g1]; field_simp; ring
  have hμ : ∑ r, u r a ^ 2 = 1 := expands_weights_sum hexp a
  have hud : ∑ r, d r * u r a = v a := (hexp v a).symm
  have hd2 : ∑ r, d r ^ 2 = 1 := by
    rw [← hv1]
    calc ∑ r, d r ^ 2 = ∑ r, d r * ∑ i, u r i * v i := sum_congr rfl fun r _ => by ring
      _ = ∑ i, v i * ∑ r, d r * u r i := by
          simp_rw [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun i _ =>
            sum_congr rfl fun r _ => by ring
      _ = ∑ i, v i ^ 2 := sum_congr rfl fun i _ => by rw [← hexp v i]; ring
  rw [sum_congr rfl fun r _ => hterm r]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hμ, hmean, hud, hd2]
  simp only [g1, c]
  ring

end Gap

/-- **Equality in the lower bound.** Under the hypotheses of `peak_resolvent_sandwich`, with no
irreducibility and no simplicity assumption, `ρ` equals the one-point rate exactly when every
other type enters `a` at the common rate `π a (1 - K a a)/(1 - π a)`. -/
theorem peak_lower_bound_eq_iff {K : Matrix ι ι ℝ} {π : ι → ℝ} {a : ι} {σ ρ : ℝ} {v : ι → ℝ}
    (hK : StationaryKernel K π) (hrev : Reversible K π) (hα : π a < 1) (hq : K a a < 1)
    (hσ : 1 < σ) (hρ : 1 < ρ) (hv : 0 < v a)
    (heig : (K * diagonal (peakFitness a σ)) *ᵥ v = ρ • v) :
    ρ = rho1pt (π a) (K a a) σ ↔ ∀ j, j ≠ a → K j a = π a * (1 - K a a) / (1 - π a) := by
  set hS := symKernel_isHermitian hK.law_pos hrev
  obtain ⟨⟨-, hμmean, hle1⟩, hres, -, -⟩ := peak_resolvent_sandwich hK hrev hα hq hσ hρ hv heig
  set S := symKernel K π
  set u : ι → ι → ℝ := fun r => ⇑(hS.eigenvectorBasis r)
  set lam := hS.eigenvalues
  set α := π a
  set q := K a a
  have hα0 : 0 < α := hK.law_pos a
  have hexp : Expands u := eigenbasis_expands hS
  have hsym : ∀ i j, S i j = S j i := symKernel_symm hK.law_pos hrev
  have heig' : ∀ r, S *ᵥ u r = lam r • u r := eigenbasis_mulVec hS
  have h1α : 0 < 1 - α := by linarith
  set θ := (q - α) / (1 - α) with hθdef
  have hqθ : q = α + (1 - α) * θ := by rw [hθdef]; field_simp; ring
  have hθ1 : θ < 1 := by rw [hθdef, div_lt_one h1α]; linarith
  set w : ι → ℝ := fun i => Real.sqrt (π i)
  have hw : S *ᵥ w = w := symKernel_perron hK
  have hw1 : ∑ i, w i ^ 2 = 1 := by
    simp_rw [w, Real.sq_sqrt (hK.law_pos _).le]; exact hK.law_sum
  have hwa : w a ^ 2 = α := Real.sq_sqrt hα0.le
  have hlt : ∀ r, lam r < ρ := fun r => lt_of_le_of_lt (hle1 r) hρ
  have hgap := jensen_gap_sq hexp hsym heig' hw hw1 a hlt (by linarith : θ < ρ) hρ
    (by rw [hwa]; exact hμmean.trans hqθ)
  rw [hwa] at hgap
  set c : ι → ℝ := fun r => (lam r - θ) * u r a - (1 - θ) * w a * ∑ i, u r i * w i
  rw [← onePoint_eq_one_iff hα0 hα hq hσ hρ]
  -- The one-point resolvent equals `1` exactly when every coefficient `c r` vanishes.
  have step1 : onePoint α θ σ ρ = 1 ↔ ∀ r, c r = 0 := by
    have hσ1 : σ - 1 ≠ 0 := by linarith
    have hκ : ∀ r, 0 < ρ / ((ρ - θ) ^ 2 * (ρ - lam r)) := fun r => by
      have := sub_pos.2 (hlt r); have : 0 < ρ - θ := by linarith
      positivity
    have e : onePoint α θ σ ρ - 1 = -(σ - 1) * ∑ r, ρ / ((ρ - θ) ^ 2 * (ρ - lam r)) * c r ^ 2 := by
      unfold onePoint; linear_combination hres - (σ - 1) * hgap
    rw [← sub_eq_zero, e, mul_eq_zero, neg_eq_zero, sub_eq_zero, or_iff_right (by linarith),
      sum_eq_zero_iff_of_nonneg fun r _ => mul_nonneg (hκ r).le (sq_nonneg _)]
    simp only [mem_univ, true_imp_iff, mul_eq_zero, (hκ _).ne', false_or, pow_eq_zero_iff,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
  -- `c r` is the `r`-th coordinate of `W = S e_a - θ e_a - (1 - θ) √α √π`.
  set W : ι → ℝ := fun j => S j a - (if j = a then θ else 0) - (1 - θ) * w a * w j
  have hc : ∀ r, c r = ∑ j, u r j * W j := fun r => by
    have h := congrFun (heig' r) a
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    have h1 : ∑ j, u r j * S j a = lam r * u r a := by
      rw [← h]; exact sum_congr rfl fun j _ => by rw [hsym j a, mul_comm]
    simp only [W, mul_sub, sum_sub_distrib, h1, mul_ite, mul_zero, sum_ite_eq', mem_univ,
      ite_true, c]
    rw [show ∑ j, u r j * ((1 - θ) * w a * w j) = (1 - θ) * w a * ∑ i, u r i * w i by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring]
    ring
  have step2 : (∀ r, c r = 0) ↔ ∀ j, W j = 0 := by
    constructor
    · intro h j; rw [hexp W j]; exact sum_eq_zero fun r _ => by rw [← hc, h, zero_mul]
    · intro h r; rw [hc]; exact sum_eq_zero fun j _ => by rw [h, mul_zero]
  -- `W` vanishes at `a` automatically and at `j ≠ a` exactly when `K j a` is the common rate.
  set sa := Real.sqrt α
  have hsa : 0 < sa := Real.sqrt_pos.2 hα0
  have hsa2 : sa ^ 2 = α := Real.sq_sqrt hα0.le
  have hWa : W a = 0 := by
    have hSaa : S a a = q := symKernel_diag hK.law_pos a
    simp only [W, ite_true, hSaa]
    linear_combination hqθ - (1 - θ) * hwa
  have hWj : ∀ j, j ≠ a → W j = Real.sqrt (π j) / sa * (K j a - α * (1 - q) / (1 - α)) := by
    intro j hj
    have hθ' : 1 - θ = (1 - q) / (1 - α) := by rw [hθdef]; field_simp; ring
    simp only [W, hj, ite_false, S, symKernel, w, hθ']
    show Real.sqrt (π j) * K j a / sa - 0 - (1 - q) / (1 - α) * sa * Real.sqrt (π j) = _
    rw [← hsa2]; field_simp; ring
  rw [step1, step2]
  constructor
  · intro h j hj
    have := h j
    rw [hWj j hj, mul_eq_zero, sub_eq_zero] at this
    rcases this with h0 | h0
    · exact absurd h0 (div_pos (Real.sqrt_pos.2 (hK.law_pos j)) hsa).ne'
    · exact h0
  · intro h j
    by_cases hj : j = a
    · rw [hj]; exact hWa
    · rw [hWj j hj, h j hj, sub_self, mul_zero]

end Minimal.Selection
