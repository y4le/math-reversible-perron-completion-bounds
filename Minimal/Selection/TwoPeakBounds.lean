import Minimal.Selection.PeakBounds

/-!
# Sharp two-peak mutation bounds

**Assumes.** Five mutation measurements at two marked sites `a ≠ b`, taken before fitness is
assigned: `α = π a`, `β = π b`, `qa = K a a`, `qb = K b b` and `h = π a K a b`. Write
`c = 1 - α - β`, `u = α (1 - qa) - h` and `v = β (1 - qb) - h`, and require exact feasibility
(`MutData.Feasible`). A realization is a finite reversible stochastic kernel with a positive
stationary law that agrees with the five measurements (`Realizes`); reducible kernels are allowed.
Fitness puts heights `sa, sb > 1` on `a` and `b` and `1` elsewhere. The growth rate
`twoPeakGrowth` is the largest generalized Rayleigh quotient
`∑ π i K i j f i f j / ∑ π i f i² / D i`, which equals the eigenvalue of any positive
eigenvector of `K * diagonal D` (`twoPeakGrowth_eq_of_eigen`). That bridge needs a strictly
positive eigenvector, which a reducible realization may lack.

**Derives.** The growth rates of all realizations form exactly the closed interval `[L, U]`, and
every value is attained on at most five states (`twoPeak_local_range`). `L` is the growth rate of
the three-cell flow with rows `(α qa, h, u)`, `(h, β qb, v)` and `(u, v, c - u - v)`; cell-constant
trial vectors give the lower bound. `U` is the growth rate of the kernel `H` that keeps the marked
flows, gives each marked site a private return state of mass `u` or `v`, and holds the remaining
mass `c - u - v`. A weighted sum-of-squares identity at `t = U` gives the upper bound. Moving
linearly from the quotient lifted to the states of `H` toward `H` changes the growth rate
continuously from `L` to `U`. `L` strictly exceeds the one-point floor `rho1pt` at each marked
site with stay probability below `1` (`twoPeak_floor_gt_onePoint`). For `c > 0` and a positive
quotient eigenvector `y`, a realization attains `L` exactly when every outside state `j` satisfies
`(y a - y C)(K j a - u/c) + (y b - y C)(K j b - v/c) = 0` (`twoPeak_floor_eq_iff`).

**Several marked sites.** The interval argument needs no special role for two sites. Measure the
masses `α i = π (P i)` and the full marked flow block `F i j = π (P i) K (P i) (P j)` at `k`
marked sites `P : Fin k ↪ ι`, with `u i = α i - ∑ j, F i j`, `c = 1 - ∑ α i` and exact
feasibility (`BlockData.Feasible`), and put heights `s i > 1` on the marked sites. The growth
rates of all realizations form exactly `[L, U]`, attained on at most `2k + 1` states
(`kPeak_local_range`). `L` is the growth rate of the `(k + 1)`-cell quotient; `U` is that of the
kernel giving each marked site a private return state of mass `u i` and holding the rest; the
same weighted sum-of-squares identity, conditional-mass lift and interpolation carry the proof.

**Refutes.** "Attaining the floor needs strong lumpability." Marking antipodal sites of the lazy
six-cycle at heights `(2, 2)` attains `L = (7 + √17)/8`, while the entrance rates into a marked
site are `1/4` from one outside state and `0` from another (`antipodalSix_attains_floor`). "The
floor holds without reversibility." The lazy directed six-cycle matches the five measurements of
the undirected cycle, yet its growth rate, a root of `4 ρ³ - 8 ρ² + 5 ρ - 2` in `(1.34, 1.35)`,
lies below `L > 1.39` (`directedSix_breaks_twoPeak_floor`).
-/

namespace Minimal.Selection

open Finset Matrix

/-! ### Stationary flows and the reversible growth rate -/

section Flow

variable {ι : Type*} [Fintype ι]

/-- The mass `∑ j, F i j` of a stationary flow at `i`. -/
def flowMass (F : Matrix ι ι ℝ) (i : ι) : ℝ := ∑ j, F i j

/-- The Rayleigh numerator `∑ F i j f i f j`. -/
def flowNum (F : Matrix ι ι ℝ) (f : ι → ℝ) : ℝ := ∑ i, ∑ j, F i j * f i * f j

/-- The Rayleigh denominator `∑ m i f i ^ 2 / D i` with fitness `D`. -/
noncomputable def flowDen (F : Matrix ι ι ℝ) (D f : ι → ℝ) : ℝ :=
  ∑ i, flowMass F i * f i ^ 2 / D i

/-- The generalized Rayleigh quotients of a flow with fitness `D`. -/
def rayleighSet (F : Matrix ι ι ℝ) (D : ι → ℝ) : Set ℝ :=
  {r | ∃ f, 0 < flowDen F D f ∧ r = flowNum F f / flowDen F D f}

/-- The reversible growth rate: the largest generalized Rayleigh quotient. -/
noncomputable def flowGrowth (F : Matrix ι ι ℝ) (D : ι → ℝ) : ℝ := sSup (rayleighSet F D)

/-- A stationary flow `F i j = π i K i j` of a reversible kernel: nonnegative and symmetric. -/
structure FlowOK (F : Matrix ι ι ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ F i j
  symm : ∀ i j, F i j = F j i

theorem FlowOK.mass_nonneg {F : Matrix ι ι ℝ} (hF : FlowOK F) (i : ι) : 0 ≤ flowMass F i :=
  sum_nonneg fun j _ => hF.nonneg i j

theorem FlowOK.sum_swap {F : Matrix ι ι ℝ} (hF : FlowOK F) (g : ι → ℝ) :
    ∑ i, ∑ j, F i j * g j = ∑ i, flowMass F i * g i := by
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [flowMass, sum_mul]
  exact sum_congr rfl fun j _ => by rw [hF.symm]

theorem flowDen_nonneg {F : Matrix ι ι ℝ} (hF : FlowOK F) {D : ι → ℝ} (hD : ∀ i, 0 < D i)
    (f : ι → ℝ) : 0 ≤ flowDen F D f :=
  sum_nonneg fun i _ => div_nonneg (mul_nonneg (hF.mass_nonneg i) (sq_nonneg _)) (hD i).le

/-- `|∑ F i j f i f j| ≤ M ∑ m i f i ^ 2 / D i` when `0 < D ≤ M`. -/
theorem abs_flowNum_le {F : Matrix ι ι ℝ} (hF : FlowOK F) {D : ι → ℝ} (hD : ∀ i, 0 < D i)
    {M : ℝ} (hM : ∀ i, D i ≤ M) (f : ι → ℝ) : |flowNum F f| ≤ M * flowDen F D f := by
  have hS : ∑ i, ∑ j, F i j * (f i ^ 2 + f j ^ 2) = 2 * ∑ i, flowMass F i * f i ^ 2 := by
    simp only [mul_add, sum_add_distrib, hF.sum_swap fun j => f j ^ 2]
    rw [two_mul]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [flowMass, sum_mul]
  have hle : ∑ i, flowMass F i * f i ^ 2 ≤ M * flowDen F D f := by
    rw [flowDen, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have h0 : 0 ≤ flowMass F i * f i ^ 2 := mul_nonneg (hF.mass_nonneg i) (sq_nonneg _)
    calc flowMass F i * f i ^ 2 = D i * (flowMass F i * f i ^ 2 / D i) := by
          field_simp [(hD i).ne']
      _ ≤ M * (flowMass F i * f i ^ 2 / D i) :=
          mul_le_mul_of_nonneg_right (hM i) (div_nonneg h0 (hD i).le)
  have h1 : 2 * flowNum F f ≤ 2 * ∑ i, flowMass F i * f i ^ 2 := by
    rw [← hS, flowNum, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    nlinarith [mul_nonneg (hF.nonneg i j) (sq_nonneg (f i - f j))]
  have h2 : -(2 * flowNum F f) ≤ 2 * ∑ i, flowMass F i * f i ^ 2 := by
    rw [← hS, flowNum, mul_sum, ← sum_neg_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_le_sum fun j _ => ?_
    nlinarith [mul_nonneg (hF.nonneg i j) (sq_nonneg (f i + f j))]
  rw [abs_le]; constructor <;> linarith

theorem bddAbove_rayleighSet {F : Matrix ι ι ℝ} (hF : FlowOK F) {D : ι → ℝ}
    (hD : ∀ i, 0 < D i) {M : ℝ} (hM : ∀ i, D i ≤ M) : BddAbove (rayleighSet F D) := by
  refine ⟨M, ?_⟩
  rintro r ⟨f, hf, rfl⟩
  rw [div_le_iff₀ hf]
  exact (le_abs_self _).trans (abs_flowNum_le hF hD hM f)

theorem le_flowGrowth {F : Matrix ι ι ℝ} {D : ι → ℝ} (hb : BddAbove (rayleighSet F D))
    {f : ι → ℝ} (hf : 0 < flowDen F D f) : flowNum F f / flowDen F D f ≤ flowGrowth F D :=
  le_csSup hb ⟨f, hf, rfl⟩

theorem flowGrowth_le {F : Matrix ι ι ℝ} {D : ι → ℝ} {t : ℝ}
    (hne : ∃ f, 0 < flowDen F D f) (h : ∀ f, 0 < flowDen F D f → flowNum F f ≤ t * flowDen F D f) :
    flowGrowth F D ≤ t := by
  obtain ⟨f, hf⟩ := hne
  refine csSup_le ⟨_, f, hf, rfl⟩ ?_
  rintro r ⟨g, hg, rfl⟩
  rw [div_le_iff₀ hg]
  exact h g hg

/-- Every trial vector obeys `∑ F f f ≤ growth · ∑ m f ^ 2 / D`, including those of zero
denominator. -/
theorem flowNum_le_growth {F : Matrix ι ι ℝ} (hF : FlowOK F) {D : ι → ℝ} (hD : ∀ i, 0 < D i)
    {M : ℝ} (hM : ∀ i, D i ≤ M) (f : ι → ℝ) :
    flowNum F f ≤ flowGrowth F D * flowDen F D f := by
  rcases (flowDen_nonneg hF hD f).eq_or_lt with h0 | hpos
  · have := abs_flowNum_le hF hD hM f
    rw [← h0, mul_zero] at this ⊢
    exact (le_abs_self _).trans this
  · have := le_flowGrowth (bddAbove_rayleighSet hF hD hM) hpos
    rwa [div_le_iff₀ hpos] at this

/-- An eigenvector of the flow equation `∑ j F i j f j = t m i f i / D i` has Rayleigh quotient
`t`. -/
theorem flowNum_of_eigen {F : Matrix ι ι ℝ} {D f : ι → ℝ} {t : ℝ}
    (heig : ∀ i, ∑ j, F i j * f j = t * flowMass F i * f i / D i) :
    flowNum F f = t * flowDen F D f := by
  rw [flowNum, flowDen, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have : ∑ j, F i j * f i * f j = f i * ∑ j, F i j * f j := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [this, heig]; ring

/-- **Ground-state certificate.** A positive solution of `∑ j F i j f j = t m i f i / D i`
bounds every Rayleigh numerator by `t` times the denominator, for reducible flows too. -/
theorem flowNum_le_of_pos_eigen {F : Matrix ι ι ℝ} (hF : FlowOK F) {D f : ι → ℝ} {t : ℝ}
    (hf : ∀ i, 0 < f i) (heig : ∀ i, ∑ j, F i j * f j = t * flowMass F i * f i / D i)
    (g : ι → ℝ) : flowNum F g ≤ t * flowDen F D g := by
  set h : ι → ℝ := fun i => g i / f i
  have hg (i : ι) : g i = f i * h i := by simp only [h]; field_simp [(hf i).ne']
  have hpt (i j : ι) : 2 * (F i j * g i * g j) ≤
      F i j * f i * f j * h i ^ 2 + F j i * f j * f i * h j ^ 2 := by
    rw [hg i, hg j, hF.symm j i]
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (hF.nonneg i j) (hf i).le) (hf j).le)
      (sq_nonneg (h i - h j))]
  have hsum : 2 * flowNum F g ≤ 2 * ∑ i, ∑ j, F i j * f i * f j * h i ^ 2 := by
    calc 2 * flowNum F g = ∑ i, ∑ j, 2 * (F i j * g i * g j) := by
          rw [flowNum, mul_sum]; simp only [mul_sum]
      _ ≤ ∑ i, ∑ j, (F i j * f i * f j * h i ^ 2 + F j i * f j * f i * h j ^ 2) :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => hpt i j
      _ = 2 * ∑ i, ∑ j, F i j * f i * f j * h i ^ 2 := by
          simp only [sum_add_distrib]
          rw [sum_comm (f := fun i j => F j i * f j * f i * h j ^ 2)]; ring
  have hrhs : ∑ i, ∑ j, F i j * f i * f j * h i ^ 2 = t * flowDen F D g := by
    rw [flowDen, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have : ∑ j, F i j * f i * f j * h i ^ 2 = f i * h i ^ 2 * ∑ j, F i j * f j := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [this, heig, hg i]
    field_simp
  linarith

/-- A positive eigenvector pins down the growth rate. -/
theorem flowGrowth_eq_of_pos_eigen {F : Matrix ι ι ℝ} (hF : FlowOK F) {D f : ι → ℝ} {t : ℝ}
    (hD : ∀ i, 0 < D i) {M : ℝ} (hM : ∀ i, D i ≤ M) (hf : ∀ i, 0 < f i)
    (heig : ∀ i, ∑ j, F i j * f j = t * flowMass F i * f i / D i) (hden : 0 < flowDen F D f) :
    flowGrowth F D = t := by
  refine le_antisymm (flowGrowth_le ⟨f, hden⟩ fun g _ => flowNum_le_of_pos_eigen hF hf heig g) ?_
  have := le_flowGrowth (bddAbove_rayleighSet hF hD hM) hden
  rwa [flowNum_of_eigen heig, mul_div_assoc, div_self hden.ne', mul_one] at this

/-! ### Dropping states of zero mass -/

theorem FlowOK.eq_zero_of_mass {F : Matrix ι ι ℝ} (hF : FlowOK F) {i : ι}
    (hi : ¬0 < flowMass F i) (j : ι) : F i j = 0 ∧ F j i = 0 := by
  have h0 : flowMass F i = 0 := le_antisymm (_root_.not_lt.mp hi) (hF.mass_nonneg i)
  have := (sum_eq_zero_iff_of_nonneg fun j _ => hF.nonneg i j).mp h0 j (mem_univ j)
  exact ⟨this, by rw [hF.symm]; exact this⟩

theorem sum_posMass {F : Matrix ι ι ℝ} (g : ι → ℝ) (hg : ∀ i, ¬0 < flowMass F i → g i = 0) :
    ∑ i : {i // 0 < flowMass F i}, g i.1 = ∑ i, g i := by
  classical
  rw [← sum_subtype (univ.filter fun i => 0 < flowMass F i) (by simp) g]
  exact sum_filter_of_ne fun i _ hne => by_contra fun h => hne (hg i h)

/-- The flow restricted to its states of positive mass. -/
def posFlow (F : Matrix ι ι ℝ) : Matrix {i // 0 < flowMass F i} {i // 0 < flowMass F i} ℝ :=
  fun i j => F i.1 j.1

theorem posFlow_mass {F : Matrix ι ι ℝ} (hF : FlowOK F) (i : {i // 0 < flowMass F i}) :
    flowMass (posFlow F) i = flowMass F i.1 :=
  sum_posMass (F := F) (fun j => F i.1 j) fun _ hj => (hF.eq_zero_of_mass hj i.1).2

theorem posFlow_num {F : Matrix ι ι ℝ} (hF : FlowOK F) (f : ι → ℝ) :
    flowNum (posFlow F) (fun i => f i.1) = flowNum F f := by
  rw [flowNum, flowNum]
  rw [← sum_posMass (F := F) (fun i => ∑ j, F i j * f i * f j) fun i hi =>
    sum_eq_zero fun j _ => by rw [(hF.eq_zero_of_mass hi j).1]; ring]
  refine sum_congr rfl fun i _ => ?_
  exact sum_posMass (F := F) (fun j => F i.1 j * f i.1 * f j) fun _ hj => by
    rw [(hF.eq_zero_of_mass hj i.1).2]; ring

theorem posFlow_den {F : Matrix ι ι ℝ} (hF : FlowOK F) (D f : ι → ℝ) :
    flowDen (posFlow F) (fun i => D i.1) (fun i => f i.1) = flowDen F D f := by
  rw [flowDen, flowDen]
  simp only [posFlow_mass hF]
  exact sum_posMass (F := F) (fun i => flowMass F i * f i ^ 2 / D i) fun i hi => by
    rw [le_antisymm (_root_.not_lt.mp hi) (hF.mass_nonneg i)]; ring

/-- States of zero mass do not affect the growth rate. -/
theorem flowGrowth_posFlow {F : Matrix ι ι ℝ} (hF : FlowOK F) (D : ι → ℝ) :
    flowGrowth (posFlow F) (fun i => D i.1) = flowGrowth F D := by
  classical
  unfold flowGrowth
  congr 1
  ext r
  constructor
  · rintro ⟨f, hf, rfl⟩
    set g : ι → ℝ := fun i => if h : 0 < flowMass F i then f ⟨i, h⟩ else 0
    have hfg : f = fun i => g i.1 := by funext i; simp [g, i.2]
    rw [hfg] at hf ⊢
    rw [posFlow_den hF] at hf
    rw [posFlow_num hF, posFlow_den hF]
    exact ⟨g, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    refine ⟨fun i => f i.1, ?_, ?_⟩
    · rwa [posFlow_den hF]
    · rw [posFlow_num hF, posFlow_den hF]

end Flow

/-! ### Five mutation measurements and the two endpoint flows -/

/-- Five mutation measurements at two marked sites, taken before fitness is assigned:
`α = π a`, `β = π b`, `qa = K a a`, `qb = K b b` and the direct flow `h = π a K a b`. -/
structure MutData where
  α : ℝ
  β : ℝ
  qa : ℝ
  qb : ℝ
  h : ℝ

namespace MutData

/-- Mass outside the marked pair. -/
def c (d : MutData) : ℝ := 1 - d.α - d.β

/-- Flow from `a` to the outside. -/
def u (d : MutData) : ℝ := d.α * (1 - d.qa) - d.h

/-- Flow from `b` to the outside. -/
def v (d : MutData) : ℝ := d.β * (1 - d.qb) - d.h

/-- Exact feasibility of the five measurements. -/
structure Feasible (d : MutData) : Prop where
  α_pos : 0 < d.α
  β_pos : 0 < d.β
  c_nonneg : 0 ≤ d.c
  qa_nonneg : 0 ≤ d.qa
  qa_le : d.qa ≤ 1
  qb_nonneg : 0 ≤ d.qb
  qb_le : d.qb ≤ 1
  h_nonneg : 0 ≤ d.h
  u_nonneg : 0 ≤ d.u
  v_nonneg : 0 ≤ d.v
  uv_le : d.u + d.v ≤ d.c

end MutData

section TwoPeak

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two-peak fitness: heights `sa` at `a`, `sb` at `b` and `1` elsewhere. -/
def twoPeakFit (a b : ι) (sa sb : ℝ) (i : ι) : ℝ := if i = a then sa else if i = b then sb else 1

omit [Fintype ι] in
theorem twoPeakFit_pos {a b : ι} {sa sb : ℝ} (hsa : 1 < sa) (hsb : 1 < sb) (i : ι) :
    0 < twoPeakFit a b sa sb i := by
  unfold twoPeakFit; split_ifs <;> linarith

omit [Fintype ι] in
theorem twoPeakFit_le {a b : ι} {sa sb : ℝ} (hsa : 1 < sa) (hsb : 1 < sb) (i : ι) :
    twoPeakFit a b sa sb i ≤ sa + sb := by
  unfold twoPeakFit; split_ifs <;> linarith

/-- A flow realizes the five measurements at the marked pair `a ≠ b`. -/
structure FlowRealizes (F : Matrix ι ι ℝ) (a b : ι) (d : MutData) : Prop where
  ok : FlowOK F
  ne : a ≠ b
  total : ∑ i, flowMass F i = 1
  mass_a : flowMass F a = d.α
  mass_b : flowMass F b = d.β
  flow_aa : F a a = d.α * d.qa
  flow_ab : F a b = d.h
  flow_bb : F b b = d.β * d.qb

/-- A reversible kernel with positive stationary law realizing the five measurements. -/
structure Realizes (d : MutData) (K : Matrix ι ι ℝ) (π : ι → ℝ) (a b : ι) : Prop where
  stat : StationaryKernel K π
  rev : Reversible K π
  ne : a ≠ b
  law_a : π a = d.α
  law_b : π b = d.β
  stay_a : K a a = d.qa
  stay_b : K b b = d.qb
  cross : π a * K a b = d.h

/-- The growth rate of `K * diagonal D` for the two-peak fitness, as the reversible variational
maximum. -/
noncomputable def twoPeakGrowth (K : Matrix ι ι ℝ) (π : ι → ℝ) (a b : ι) (sa sb : ℝ) : ℝ :=
  flowGrowth (fun i j => π i * K i j) (twoPeakFit a b sa sb)

omit [DecidableEq ι] in
theorem Realizes.flow {d : MutData} {K : Matrix ι ι ℝ} {π : ι → ℝ} {a b : ι}
    (h : Realizes d K π a b) : FlowRealizes (fun i j => π i * K i j) a b d := by
  have hm (i : ι) : flowMass (fun i j => π i * K i j) i = π i := by
    show ∑ j, π i * K i j = π i
    rw [← mul_sum, h.stat.row_sum i, mul_one]
  refine ⟨⟨fun i j => mul_nonneg (h.stat.law_pos i).le (h.stat.nonneg i j), h.rev⟩, h.ne, ?_,
    ?_, ?_, ?_, h.cross, ?_⟩
  · simp only [hm]; exact h.stat.law_sum
  · rw [hm, h.law_a]
  · rw [hm, h.law_b]
  · show π a * K a a = d.α * d.qa; rw [h.law_a, h.stay_a]
  · show π b * K b b = d.β * d.qb; rw [h.law_b, h.stay_b]

/-- The variational growth rate is the Perron root: a positive eigenvector of `K * diagonal D`
pins it down, for reducible kernels too. -/
theorem twoPeakGrowth_eq_of_eigen {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : StationaryKernel K π)
    (hrev : Reversible K π) {a b : ι} {sa sb : ℝ} (hsa : 1 < sa) (hsb : 1 < sb) {ρ : ℝ}
    {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (heig : (K * diagonal (twoPeakFit a b sa sb)) *ᵥ v = ρ • v) :
    twoPeakGrowth K π a b sa sb = ρ := by
  set D := twoPeakFit a b sa sb
  have hD := twoPeakFit_pos (a := a) (b := b) hsa hsb
  have hF : FlowOK (fun i j => π i * K i j) :=
    ⟨fun i j => mul_nonneg (hK.law_pos i).le (hK.nonneg i j), hrev⟩
  have hm (i : ι) : flowMass (fun i j => π i * K i j) i = π i := by
    show ∑ j, π i * K i j = π i
    rw [← mul_sum, hK.row_sum i, mul_one]
  have hrow (i : ι) : ∑ j, K i j * (D j * v j) = ρ * v i := by
    have := congrFun heig i
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
      mul_zero, sum_ite_eq', mem_univ, ite_true, Pi.smul_apply, smul_eq_mul] at this
    rw [← this]; exact sum_congr rfl fun j _ => by ring
  refine flowGrowth_eq_of_pos_eigen hF hD (twoPeakFit_le hsa hsb) (f := fun i => D i * v i)
    (fun i => mul_pos (hD i) (hv i)) (fun i => ?_) ?_
  · rw [hm]
    have : ∑ j, π i * K i j * (D j * v j) = π i * ∑ j, K i j * (D j * v j) := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [this, hrow]; field_simp [(hD i).ne']; rfl
  · obtain ⟨i⟩ : Nonempty ι := ⟨a⟩
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun i => flowMass (fun i j => π i * K i j) i *
      (D i * v i) ^ 2 / D i) (fun j _ => div_nonneg (mul_nonneg (hF.mass_nonneg j)
        (sq_nonneg _)) (hD j).le) (mem_univ a))
    rw [hm]
    have := mul_pos (hD a) (hv a)
    have := hK.law_pos a
    have := hD a
    positivity

/-- The marked lift `x` at `a`, `y` at `b`, `z` elsewhere. -/
def liftFn (a b : ι) (x y z : ℝ) (i : ι) : ℝ := if i = a then x else if i = b then y else z

theorem sum_liftFn {a b : ι} (hab : a ≠ b) (x y z : ℝ) (w : ι → ℝ) :
    ∑ i, liftFn a b x y z i * w i = z * ∑ i, w i + (x - z) * w a + (y - z) * w b := by
  have hpt (i : ι) : liftFn a b x y z i * w i =
      z * w i + (if i = a then (x - z) * w i else 0) + (if i = b then (y - z) * w i else 0) := by
    unfold liftFn
    by_cases ha : i = a
    · subst ha; simp [hab]; ring
    · by_cases hb : i = b
      · subst hb; simp [ha]; ring
      · simp [ha, hb]
  simp only [hpt, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true]

omit [DecidableEq ι] in
theorem FlowRealizes.col {F : Matrix ι ι ℝ} {a b : ι} {d : MutData} (hR : FlowRealizes F a b d)
    (k : ι) : ∑ i, F i k = flowMass F k := by
  rw [flowMass]; exact sum_congr rfl fun i _ => hR.ok.symm i k

/-- The Rayleigh numerator of a marked lift depends only on the five measurements. -/
theorem FlowRealizes.num_lift {F : Matrix ι ι ℝ} {a b : ι} {d : MutData}
    (hR : FlowRealizes F a b d) (x y z : ℝ) :
    flowNum F (liftFn a b x y z) =
      z * (z + (x - z) * d.α + (y - z) * d.β) +
      (x - z) * (z * d.α + (x - z) * (d.α * d.qa) + (y - z) * d.h) +
      (y - z) * (z * d.β + (x - z) * d.h + (y - z) * (d.β * d.qb)) := by
  have hrow (i : ι) : ∑ j, F i j * liftFn a b x y z i * liftFn a b x y z j =
      liftFn a b x y z i * (z * flowMass F i + (x - z) * F i a + (y - z) * F i b) := by
    have := sum_liftFn hR.ne x y z (F i)
    rw [flowMass, ← this, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have hba : F b a = d.h := by rw [hR.ok.symm, hR.flow_ab]
  rw [flowNum]
  simp only [hrow, mul_add, sum_add_distrib]
  rw [show ∑ i, liftFn a b x y z i * (z * flowMass F i) =
      z * ∑ i, liftFn a b x y z i * flowMass F i by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by ring,
    show ∑ i, liftFn a b x y z i * ((x - z) * F i a) =
      (x - z) * ∑ i, liftFn a b x y z i * F i a by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by ring,
    show ∑ i, liftFn a b x y z i * ((y - z) * F i b) =
      (y - z) * ∑ i, liftFn a b x y z i * F i b by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by ring,
    sum_liftFn hR.ne, sum_liftFn hR.ne, sum_liftFn hR.ne (w := fun i => F i b), hR.col a, hR.col b,
    hR.total, hR.mass_a, hR.mass_b, hR.flow_aa, hR.flow_ab, hR.flow_bb, hba]
  ring

/-- The Rayleigh denominator of a marked lift. -/
theorem FlowRealizes.den_lift {F : Matrix ι ι ℝ} {a b : ι} {d : MutData}
    (hR : FlowRealizes F a b d) (sa sb x y z : ℝ) :
    flowDen F (twoPeakFit a b sa sb) (liftFn a b x y z) =
      d.α * x ^ 2 / sa + d.β * y ^ 2 / sb + d.c * z ^ 2 := by
  have hpt (i : ι) : flowMass F i * liftFn a b x y z i ^ 2 / twoPeakFit a b sa sb i =
      liftFn a b (x ^ 2 / sa) (y ^ 2 / sb) (z ^ 2) i * flowMass F i := by
    unfold liftFn twoPeakFit; split_ifs <;> ring
  rw [flowDen]; simp only [hpt]
  rw [sum_liftFn hR.ne, hR.total, hR.mass_a, hR.mass_b, MutData.c]; ring

/-- The flow on the three cells `a, b, C`: rows `(α qa, h, u)`, `(h, β qb, v)`,
`(u, v, c - u - v)`. -/
def MutData.flow3 (d : MutData) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![d.α * d.qa, d.h, d.u; d.h, d.β * d.qb, d.v; d.u, d.v, d.c - d.u - d.v]

/-- The upper endpoint flow `H`: the marked `2 × 2` flows, a private return state of mass `u`
for `a`, one of mass `v` for `b`, and a holding state of mass `c - u - v`. -/
def MutData.flow5 (d : MutData) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![d.α * d.qa, d.h, d.u, 0, 0; d.h, d.β * d.qb, 0, d.v, 0; d.u, 0, 0, 0, 0;
    0, d.v, 0, 0, 0; 0, 0, 0, 0, d.c - d.u - d.v]

/-- The lower endpoint `L(d, s)`: the growth rate of the three-cell flow. -/
noncomputable def twoPeakLower (d : MutData) (sa sb : ℝ) : ℝ :=
  flowGrowth d.flow3 (twoPeakFit 0 1 sa sb)

/-- The upper endpoint `U(d, s)`: the growth rate of `H`. -/
noncomputable def twoPeakUpper (d : MutData) (sa sb : ℝ) : ℝ :=
  flowGrowth d.flow5 (twoPeakFit 0 1 sa sb)

theorem flow3_realizes {d : MutData} (hd : d.Feasible) : FlowRealizes d.flow3 0 1 d := by
  have := hd.uv_le
  refine ⟨⟨fun i j => ?_, fun i j => ?_⟩, by decide, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · fin_cases i <;> fin_cases j <;>
      simp [MutData.flow3, hd.h_nonneg, hd.u_nonneg, hd.v_nonneg] <;>
      first | linarith | exact mul_nonneg hd.α_pos.le hd.qa_nonneg |
        exact mul_nonneg hd.β_pos.le hd.qb_nonneg
  · fin_cases i <;> fin_cases j <;> rfl
  · simp [flowMass, MutData.flow3, Fin.sum_univ_three, MutData.c, MutData.u, MutData.v]; ring
  · simp [flowMass, MutData.flow3, Fin.sum_univ_three, MutData.u]; ring
  · simp [flowMass, MutData.flow3, Fin.sum_univ_three, MutData.v]; ring

theorem flow5_realizes {d : MutData} (hd : d.Feasible) : FlowRealizes d.flow5 0 1 d := by
  have := hd.uv_le
  refine ⟨⟨fun i j => ?_, fun i j => ?_⟩, by decide, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · fin_cases i <;> fin_cases j <;>
      simp [MutData.flow5, hd.h_nonneg, hd.u_nonneg, hd.v_nonneg] <;>
      first | linarith | exact mul_nonneg hd.α_pos.le hd.qa_nonneg |
        exact mul_nonneg hd.β_pos.le hd.qb_nonneg
  · fin_cases i <;> fin_cases j <;> rfl
  · simp [flowMass, MutData.flow5, Fin.sum_univ_five, MutData.c, MutData.u, MutData.v]; ring
  · simp [flowMass, MutData.flow5, Fin.sum_univ_five, MutData.u]; ring
  · simp [flowMass, MutData.flow5, Fin.sum_univ_five, MutData.v]; ring

theorem liftFn_fin3 (f : Fin 3 → ℝ) : liftFn 0 1 (f 0) (f 1) (f 2) = f := by
  funext i; fin_cases i <;> rfl

theorem FlowRealizes.bdd {F : Matrix ι ι ℝ} {a b : ι} {d : MutData} (hR : FlowRealizes F a b d)
    {sa sb : ℝ} (hsa : 1 < sa) (hsb : 1 < sb) : BddAbove (rayleighSet F (twoPeakFit a b sa sb)) :=
  bddAbove_rayleighSet hR.ok (twoPeakFit_pos hsa hsb) (twoPeakFit_le hsa hsb)

theorem FlowRealizes.den_one_pos {F : Matrix ι ι ℝ} {a b : ι} {d : MutData}
    (hR : FlowRealizes F a b d) (hd : d.Feasible) {sa sb : ℝ} (hsa : 1 < sa) (hsb : 1 < sb) :
    0 < flowDen F (twoPeakFit a b sa sb) (liftFn a b 1 1 1) := by
  rw [hR.den_lift]
  have := hd.c_nonneg
  have : 0 < d.α * 1 ^ 2 / sa := by have := hd.α_pos; positivity
  have : 0 ≤ d.β * 1 ^ 2 / sb := by have := hd.β_pos; positivity
  nlinarith

/-- Every realizing flow grows faster than `1`. -/
theorem FlowRealizes.one_lt {F : Matrix ι ι ℝ} {a b : ι} {d : MutData}
    (hR : FlowRealizes F a b d) (hd : d.Feasible) {sa sb : ℝ} (hsa : 1 < sa) (hsb : 1 < sb) :
    1 < flowGrowth F (twoPeakFit a b sa sb) := by
  have hpos := hR.den_one_pos hd hsa hsb
  refine lt_of_lt_of_le ?_ (le_flowGrowth (hR.bdd hsa hsb) hpos)
  rw [hR.den_lift] at hpos
  rw [hR.num_lift, hR.den_lift, lt_div_iff₀ hpos]
  have hα := hd.α_pos; have hβ := hd.β_pos
  have h1 : d.α * 1 ^ 2 / sa < d.α := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  have h2 : d.β * 1 ^ 2 / sb < d.β := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  simp only [MutData.c] at *
  nlinarith

/-- **Lower endpoint.** Every realizing flow has growth at least `L(d, s)`: the cell-constant trial
vectors reproduce the three-cell Rayleigh quotients. -/
theorem FlowRealizes.lower_le {F : Matrix ι ι ℝ} {a b : ι} {d : MutData}
    (hR : FlowRealizes F a b d) (hd : d.Feasible) {sa sb : ℝ} (hsa : 1 < sa) (hsb : 1 < sb) :
    twoPeakLower d sa sb ≤ flowGrowth F (twoPeakFit a b sa sb) := by
  have h3 := flow3_realizes hd
  refine csSup_le ⟨_, _, h3.den_one_pos hd hsa hsb, rfl⟩ ?_
  rintro r ⟨f, hf, rfl⟩
  rw [← liftFn_fin3 f] at hf ⊢
  rw [h3.den_lift, ← hR.den_lift sa sb (f 0) (f 1) (f 2)] at hf
  rw [h3.num_lift, h3.den_lift, ← hR.num_lift (f 0) (f 1) (f 2),
    ← hR.den_lift sa sb (f 0) (f 1) (f 2)]
  exact le_flowGrowth (hR.bdd hsa hsb) hf

/-- Indicator of the marked pair. -/
def pairInd (a b : ι) (i : ι) : ℝ := if i = a ∨ i = b then 1 else 0

theorem sum_pairInd {a b : ι} (hab : a ≠ b) (G : ι → ℝ) :
    ∑ i, pairInd a b i * G i = G a + G b := by
  have hpt (i : ι) : pairInd a b i * G i =
      (if i = a then G i else 0) + (if i = b then G i else 0) := by
    unfold pairInd
    by_cases ha : i = a
    · subst ha; simp [hab]
    · by_cases hb : i = b
      · subst hb; simp [ha]
      · simp [ha, hb]
  simp only [hpt, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

omit [Fintype ι] in
theorem pairInd_cases (a b i : ι) : pairInd a b i = 0 ∨ pairInd a b i = 1 := by
  unfold pairInd; split_ifs <;> simp

/-- The pointwise symmetrized inequality behind the upper certificate. -/
theorem pair_term_le {pi pj φ fi fj t : ℝ} (hpi : pi = 0 ∨ pi = 1) (hpj : pj = 0 ∨ pj = 1)
    (hφ : 0 ≤ φ) (ht : 1 ≤ t) :
    (φ * fi * fj - t * (1 - pi) * φ * fi ^ 2) + (φ * fj * fi - t * (1 - pj) * φ * fj ^ 2) ≤
      (pi * pj * φ * fi * fj + pi * (1 - pj) * φ * fi ^ 2 / t) +
      (pj * pi * φ * fj * fi + pj * (1 - pi) * φ * fj ^ 2 / t) := by
  have ht0 : 0 < t := by linarith
  rcases hpi with rfl | rfl <;> rcases hpj with rfl | rfl
  · have hA := mul_nonneg hφ (sq_nonneg (fi - fj))
    have hB := mul_nonneg (mul_nonneg hφ (sq_nonneg fi)) (sub_nonneg.mpr ht)
    have hC := mul_nonneg (mul_nonneg hφ (sq_nonneg fj)) (sub_nonneg.mpr ht)
    simp only [mul_zero, zero_mul, sub_zero, mul_one, zero_div, add_zero]
    nlinarith [hA, hB, hC]
  · have : 2 * (φ * fi * fj) - t * φ * fi ^ 2 ≤ φ * fj ^ 2 / t := by
      rw [le_div_iff₀ ht0]; nlinarith [mul_nonneg hφ (sq_nonneg (fj - t * fi))]
    simp only [mul_zero, zero_mul, sub_zero, mul_one, one_mul, sub_self, zero_div, zero_add,
      add_zero]
    nlinarith
  · have : 2 * (φ * fi * fj) - t * φ * fj ^ 2 ≤ φ * fi ^ 2 / t := by
      rw [le_div_iff₀ ht0]; nlinarith [mul_nonneg hφ (sq_nonneg (fi - t * fj))]
    simp only [mul_zero, zero_mul, sub_zero, mul_one, one_mul, sub_self, zero_div, zero_add,
      add_zero]
    nlinarith
  · simp only [mul_zero, zero_mul, sub_zero, mul_one, one_mul, sub_self, zero_div, add_zero]
    nlinarith

/-- **Upper certificate.** If the two-site form
`B(x, y) = α qa x² + 2 h x y + β qb y² + (u x² + v y²)/t - t (α x²/sa + β y²/sb)` is nonpositive,
every realizing flow satisfies `∑ F f f ≤ t ∑ m f² / D`. The shifted form
`∑ F f f - t ∑ m f² / D` falls short of `B(f a, f b)` by the weighted sum of squares
`∑ F i j (f i - t f j)² / t` over marked-outside pairs, `½ ∑ F j k (f j - f k)²` over outside
pairs and `(t - 1) ∑ F j k f j²` over outside pairs. -/
theorem FlowRealizes.num_le_of_B {F : Matrix ι ι ℝ} {a b : ι} {d : MutData}
    (hR : FlowRealizes F a b d) {sa sb t : ℝ} (ht : 1 ≤ t)
    (hB : ∀ x y, d.α * d.qa * x ^ 2 + 2 * d.h * x * y + d.β * d.qb * y ^ 2 +
      (d.u * x ^ 2 + d.v * y ^ 2) / t - t * (d.α * x ^ 2 / sa + d.β * y ^ 2 / sb) ≤ 0)
    (f : ι → ℝ) : flowNum F f ≤ t * flowDen F (twoPeakFit a b sa sb) f := by
  set p := pairInd a b
  have hab := hR.ne
  set E : ι → ι → ℝ := fun i j => F i j * f i * f j - t * (1 - p i) * F i j * f i ^ 2
  set W : ι → ι → ℝ := fun i j =>
    p i * p j * F i j * f i * f j + p i * (1 - p j) * F i j * f i ^ 2 / t
  have hEW : ∑ i, ∑ j, E i j ≤ ∑ i, ∑ j, W i j := by
    have h2 : ∑ i, ∑ j, (E i j + E j i) ≤ ∑ i, ∑ j, (W i j + W j i) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => by
        simp only [E, W]; rw [hR.ok.symm j i]
        exact pair_term_le (pairInd_cases a b i) (pairInd_cases a b j) (hR.ok.nonneg i j) ht
    simp only [sum_add_distrib] at h2
    rw [sum_comm (f := fun i j => E j i), sum_comm (f := fun i j => W j i)] at h2
    linarith
  have hEval : ∑ i, ∑ j, E i j =
      flowNum F f - t * ∑ i, ∑ j, (1 - p i) * F i j * f i ^ 2 := by
    simp only [E, sum_sub_distrib, flowNum, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hrow (i : ι) : ∑ j, W i j = p i * (p a * F i a * f i * f a + p b * F i b * f i * f b +
      f i ^ 2 / t * (flowMass F i - (F i a + F i b))) := by
    have h1 := sum_pairInd hab (fun j => F i j * f i * f j)
    have h2 := sum_pairInd hab (fun j => F i j)
    simp only [W]
    have : ∑ j, (p i * p j * F i j * f i * f j + p i * (1 - p j) * F i j * f i ^ 2 / t) =
        p i * (∑ j, p j * (F i j * f i * f j) +
          f i ^ 2 / t * (∑ j, F i j - ∑ j, p j * F i j)) := by
      rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [this, h1, h2, ← flowMass]
    simp only [p, pairInd, true_or, or_true, ite_true]; ring
  have hWval : ∑ i, ∑ j, W i j = d.α * d.qa * f a ^ 2 + 2 * d.h * f a * f b +
      d.β * d.qb * f b ^ 2 + (d.u * f a ^ 2 + d.v * f b ^ 2) / t := by
    simp only [hrow]
    rw [sum_pairInd hab (fun i => p a * F i a * f i * f a + p b * F i b * f i * f b +
      f i ^ 2 / t * (flowMass F i - (F i a + F i b)))]
    have hba : F b a = d.h := by rw [hR.ok.symm, hR.flow_ab]
    simp only [p, pairInd, true_or, or_true, ite_true]
    rw [hR.flow_aa, hR.flow_ab, hR.flow_bb, hba, hR.mass_a, hR.mass_b]
    simp only [MutData.u, MutData.v]; ring
  have hDen : flowDen F (twoPeakFit a b sa sb) f = d.α * f a ^ 2 / sa + d.β * f b ^ 2 / sb +
      ∑ i, ∑ j, (1 - p i) * F i j * f i ^ 2 := by
    have hpt (i : ι) : flowMass F i * f i ^ 2 / twoPeakFit a b sa sb i =
        p i * (flowMass F i * f i ^ 2 / twoPeakFit a b sa sb i) +
          ∑ j, (1 - p i) * F i j * f i ^ 2 := by
      rw [show ∑ j, (1 - p i) * F i j * f i ^ 2 = (1 - p i) * flowMass F i * f i ^ 2 by
        rw [flowMass, mul_sum, sum_mul]]
      simp only [p, pairInd, twoPeakFit]
      by_cases ha : i = a
      · subst ha; simp
      · by_cases hb : i = b
        · subst hb; simp [ha]
        · simp [ha, hb]
    rw [flowDen, sum_congr rfl fun i _ => hpt i, sum_add_distrib, sum_pairInd hab]
    simp only [twoPeakFit, ite_true, hab, hab.symm, ite_false, hR.mass_a, hR.mass_b]
  have := hB (f a) (f b)
  rw [hDen]
  linarith

/-! ### The upper endpoint -/

theorem flowDen_congr {κ : Type*} [Fintype κ] {F G : Matrix κ κ ℝ}
    (h : ∀ i, flowMass F i = flowMass G i) (D f : κ → ℝ) : flowDen F D f = flowDen G D f := by
  simp only [flowDen, h]

theorem den5_eq {d : MutData} (hd : d.Feasible) (sa sb : ℝ) (g : Fin 5 → ℝ) :
    flowDen d.flow5 (twoPeakFit 0 1 sa sb) g = d.α * g 0 ^ 2 / sa + d.β * g 1 ^ 2 / sb +
      d.u * g 2 ^ 2 + d.v * g 3 ^ 2 + (d.c - d.u - d.v) * g 4 ^ 2 := by
  have h5 := flow5_realizes hd
  rw [flowDen, Fin.sum_univ_five, h5.mass_a, h5.mass_b]
  simp [flowMass, MutData.flow5, Fin.sum_univ_five, twoPeakFit]

/-- At `t = U` the two-site form `B` is nonpositive: it is the shifted quadratic form of `H` at the
extension `x / t`, `y / t` to the private states and `0` to the holding state. -/
theorem upper_B {d : MutData} (hd : d.Feasible) {sa sb : ℝ} (hsa : 1 < sa) (hsb : 1 < sb)
    (x y : ℝ) :
    d.α * d.qa * x ^ 2 + 2 * d.h * x * y + d.β * d.qb * y ^ 2 +
      (d.u * x ^ 2 + d.v * y ^ 2) / twoPeakUpper d sa sb -
      twoPeakUpper d sa sb * (d.α * x ^ 2 / sa + d.β * y ^ 2 / sb) ≤ 0 := by
  have h5 := flow5_realizes hd
  set U := twoPeakUpper d sa sb
  have hU : 1 < U := h5.one_lt hd hsa hsb
  set g : Fin 5 → ℝ := ![x, y, x / U, y / U, 0]
  have hle := flowNum_le_growth h5.ok (twoPeakFit_pos (a := (0 : Fin 5)) (b := 1) hsa hsb)
    (twoPeakFit_le hsa hsb) g
  have hnum : flowNum d.flow5 g = d.α * d.qa * x ^ 2 + 2 * d.h * x * y + d.β * d.qb * y ^ 2 +
      2 * d.u * x * (x / U) + 2 * d.v * y * (y / U) := by
    simp [flowNum, MutData.flow5, Fin.sum_univ_five, g]; ring
  rw [den5_eq hd, hnum, show flowGrowth d.flow5 (twoPeakFit 0 1 sa sb) = U from rfl] at hle
  have hU0 : U ≠ 0 := by positivity
  have : d.α * d.qa * x ^ 2 + 2 * d.h * x * y + d.β * d.qb * y ^ 2 +
      (d.u * x ^ 2 + d.v * y ^ 2) / U -
      U * (d.α * x ^ 2 / sa + d.β * y ^ 2 / sb) =
      d.α * d.qa * x ^ 2 + 2 * d.h * x * y + d.β * d.qb * y ^ 2 + 2 * d.u * x * (x / U) +
        2 * d.v * y * (y / U) - U * (d.α * ![x, y, x / U, y / U, 0] 0 ^ 2 / sa +
          d.β * ![x, y, x / U, y / U, 0] 1 ^ 2 / sb + d.u * ![x, y, x / U, y / U, 0] 2 ^ 2 +
          d.v * ![x, y, x / U, y / U, 0] 3 ^ 2 +
          (d.c - d.u - d.v) * ![x, y, x / U, y / U, 0] 4 ^ 2) := by
    simp; field_simp; ring
  rw [this]; linarith

/-- **Upper endpoint.** Every realizing flow has growth at most `U(d, s)`. -/
theorem FlowRealizes.le_upper {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Matrix ι ι ℝ}
    {a b : ι} {d : MutData} (hR : FlowRealizes F a b d) (hd : d.Feasible) {sa sb : ℝ}
    (hsa : 1 < sa) (hsb : 1 < sb) : flowGrowth F (twoPeakFit a b sa sb) ≤ twoPeakUpper d sa sb :=
  flowGrowth_le ⟨_, hR.den_one_pos hd hsa hsb⟩ fun f _ =>
    hR.num_le_of_B ((flow5_realizes hd).one_lt hd hsa hsb).le (upper_B hd hsa hsb) f

/-! ### The lifted quotient and the interpolation -/

/-- The three-cell quotient lifted to the states of `H`: transitions into the outside cell are
spread by conditional stationary mass. -/
noncomputable def MutData.flowLift (d : MutData) : Matrix (Fin 5) (Fin 5) ℝ :=
  let u := d.u; let v := d.v; let e := d.c - d.u - d.v; let c := d.c
  !![d.α * d.qa, d.h, u * u / c, u * v / c, u * e / c;
    d.h, d.β * d.qb, v * u / c, v * v / c, v * e / c;
    u * u / c, v * u / c, e * u * u / c ^ 2, e * u * v / c ^ 2, e * u * e / c ^ 2;
    u * v / c, v * v / c, e * v * u / c ^ 2, e * v * v / c ^ 2, e * v * e / c ^ 2;
    u * e / c, v * e / c, e * e * u / c ^ 2, e * e * v / c ^ 2, e * e * e / c ^ 2]

theorem MutData.Feasible.zero_of_c {d : MutData} (hd : d.Feasible) (hc : d.c = 0) :
    d.u = 0 ∧ d.v = 0 := by
  have := hd.uv_le; have := hd.u_nonneg; have := hd.v_nonneg
  constructor <;> linarith

theorem flowLift_mass {d : MutData} (hd : d.Feasible) (i : Fin 5) :
    flowMass d.flowLift i = flowMass d.flow5 i := by
  rcases hd.c_nonneg.eq_or_lt with hc | hc
  · obtain ⟨hu, hv⟩ := hd.zero_of_c hc.symm
    fin_cases i <;>
      simp [flowMass, MutData.flowLift, MutData.flow5, Fin.sum_univ_five, ← hc, hu, hv]
  · have hc0 : d.c ≠ 0 := hc.ne'
    fin_cases i <;> simp [flowMass, MutData.flowLift, MutData.flow5, Fin.sum_univ_five] <;>
      field_simp <;> ring

theorem flowLift_realizes {d : MutData} (hd : d.Feasible) : FlowRealizes d.flowLift 0 1 d := by
  have h5 := flow5_realizes hd
  have := hd.uv_le; have hu := hd.u_nonneg; have hv := hd.v_nonneg; have hc := hd.c_nonneg
  have he : 0 ≤ d.c - d.u - d.v := by linarith
  refine ⟨⟨fun i j => ?_, fun i j => ?_⟩, by decide, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · fin_cases i <;> fin_cases j <;> simp [MutData.flowLift] <;>
      first | positivity | exact hd.h_nonneg | exact mul_nonneg hd.α_pos.le hd.qa_nonneg |
        exact mul_nonneg hd.β_pos.le hd.qb_nonneg
  · fin_cases i <;> fin_cases j <;> simp [MutData.flowLift] <;> ring
  · simp only [flowLift_mass hd]; exact h5.total
  · rw [flowLift_mass hd]; exact h5.mass_a
  · rw [flowLift_mass hd]; exact h5.mass_b

/-- The lifted quotient has growth exactly `L(d, s)`: it acts on cell-constant vectors as the
quotient and its outside fluctuations only add denominator. -/
theorem flowLift_growth {d : MutData} (hd : d.Feasible) {sa sb : ℝ} (hsa : 1 < sa)
    (hsb : 1 < sb) : flowGrowth d.flowLift (twoPeakFit 0 1 sa sb) = twoPeakLower d sa sb := by
  have hl := flowLift_realizes hd
  have h3 := flow3_realizes hd
  refine le_antisymm (flowGrowth_le ⟨_, hl.den_one_pos hd hsa hsb⟩ fun g _ => ?_)
    (hl.lower_le hd hsa hsb)
  have hL : 0 ≤ twoPeakLower d sa sb := (h3.one_lt hd hsa hsb).le.trans' zero_le_one
  set zb := (d.u * g 2 + d.v * g 3 + (d.c - d.u - d.v) * g 4) / d.c
  set y : Fin 3 → ℝ := ![g 0, g 1, zb]
  have hu := hd.u_nonneg; have hv := hd.v_nonneg; have := hd.uv_le
  have he : 0 ≤ d.c - d.u - d.v := by linarith
  have hnum : flowNum d.flowLift g = flowNum d.flow3 y := by
    rcases hd.c_nonneg.eq_or_lt with hc | hc
    · obtain ⟨hu0, hv0⟩ := hd.zero_of_c hc.symm
      simp [flowNum, MutData.flowLift, MutData.flow3, Fin.sum_univ_five, Fin.sum_univ_three, y,
        zb, ← hc, hu0, hv0]
    · have hc0 : d.c ≠ 0 := hc.ne'
      simp [flowNum, MutData.flowLift, MutData.flow3, Fin.sum_univ_five, Fin.sum_univ_three, y,
        zb]
      field_simp; ring
  have hden : flowDen d.flow3 (twoPeakFit 0 1 sa sb) y ≤
      flowDen d.flowLift (twoPeakFit 0 1 sa sb) g := by
    rw [flowDen_congr (flowLift_mass hd), den5_eq hd, ← liftFn_fin3 y, h3.den_lift]
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rcases hd.c_nonneg.eq_or_lt with hc | hc
    · obtain ⟨hu0, hv0⟩ := hd.zero_of_c hc.symm
      simp [zb, ← hc, hu0, hv0]
    · have key : d.c * zb ^ 2 ≤ d.u * g 2 ^ 2 + d.v * g 3 ^ 2 + (d.c - d.u - d.v) * g 4 ^ 2 := by
        simp only [zb, div_pow]
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg (mul_nonneg hu hv) (sq_nonneg (g 2 - g 3)),
          mul_nonneg (mul_nonneg hu he) (sq_nonneg (g 2 - g 4)),
          mul_nonneg (mul_nonneg hv he) (sq_nonneg (g 3 - g 4))]
      linarith
  rw [hnum]
  calc flowNum d.flow3 y ≤ twoPeakLower d sa sb * flowDen d.flow3 (twoPeakFit 0 1 sa sb) y :=
        flowNum_le_growth h3.ok (twoPeakFit_pos hsa hsb) (twoPeakFit_le hsa hsb) y
    _ ≤ _ := mul_le_mul_of_nonneg_left hden hL

/-- The convex interpolation `(1 - θ) Q_lift + θ H`. -/
noncomputable def MutData.flowMix (d : MutData) (θ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => (1 - θ) * d.flowLift i j + θ * d.flow5 i j

theorem flowMix_mass {d : MutData} (hd : d.Feasible) (θ : ℝ) (i : Fin 5) :
    flowMass (d.flowMix θ) i = flowMass d.flow5 i := by
  simp only [flowMass, MutData.flowMix, sum_add_distrib, ← mul_sum]
  rw [show ∑ j, d.flowLift i j = flowMass d.flowLift i from rfl, flowLift_mass hd]
  simp only [flowMass]; ring

theorem flowMix_realizes {d : MutData} (hd : d.Feasible) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    FlowRealizes (d.flowMix θ) 0 1 d := by
  have hl := flowLift_realizes hd
  have h5 := flow5_realizes hd
  have hm := flowMix_mass hd θ
  refine ⟨⟨fun i j => ?_, fun i j => ?_⟩, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact add_nonneg (mul_nonneg (by linarith) (hl.ok.nonneg i j))
      (mul_nonneg h0 (h5.ok.nonneg i j))
  · simp only [MutData.flowMix, hl.ok.symm i j, h5.ok.symm i j]
  · simp only [hm]; exact h5.total
  · rw [hm]; exact h5.mass_a
  · rw [hm]; exact h5.mass_b
  · simp only [MutData.flowMix, hl.flow_aa, h5.flow_aa]; ring
  · simp only [MutData.flowMix, hl.flow_ab, h5.flow_ab]; ring
  · simp only [MutData.flowMix, hl.flow_bb, h5.flow_bb]; ring

theorem flowNum_mix (d : MutData) (θ : ℝ) (f : Fin 5 → ℝ) :
    flowNum (d.flowMix θ) f = (1 - θ) * flowNum d.flowLift f + θ * flowNum d.flow5 f := by
  simp only [flowNum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [MutData.flowMix]; ring

/-- The growth rate along the interpolation is Lipschitz in `θ`. -/
theorem flowMix_growth_le {d : MutData} (hd : d.Feasible) {sa sb : ℝ} (hsa : 1 < sa)
    (hsb : 1 < sb) {θ θ' : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (h0' : 0 ≤ θ') (h1' : θ' ≤ 1) :
    flowGrowth (d.flowMix θ) (twoPeakFit 0 1 sa sb) ≤
      flowGrowth (d.flowMix θ') (twoPeakFit 0 1 sa sb) + 2 * (sa + sb) * |θ - θ'| := by
  have hR := flowMix_realizes hd h0 h1
  have hR' := flowMix_realizes hd h0' h1'
  have hl := flowLift_realizes hd
  have h5 := flow5_realizes hd
  have hD := twoPeakFit_pos (a := (0 : Fin 5)) (b := 1) hsa hsb
  have hM := twoPeakFit_le (a := (0 : Fin 5)) (b := 1) hsa hsb
  refine flowGrowth_le ⟨_, hR.den_one_pos hd hsa hsb⟩ fun f _ => ?_
  have hd1 := flowDen_congr (flowMix_mass hd θ) (twoPeakFit 0 1 sa sb) f
  have hd2 := flowDen_congr (flowMix_mass hd θ') (twoPeakFit 0 1 sa sb) f
  have hdl := flowDen_congr (flowLift_mass hd) (twoPeakFit 0 1 sa sb) f
  have b5 := abs_flowNum_le h5.ok hD hM f
  have bl := abs_flowNum_le hl.ok hD hM f
  have hθ' := flowNum_le_growth hR'.ok hD hM f
  rw [flowNum_mix] at hθ' ⊢
  rw [hd1]; rw [hd2] at hθ'; rw [hdl] at bl
  set N5 := flowNum d.flow5 f
  set Nl := flowNum d.flowLift f
  set Dn := flowDen d.flow5 (twoPeakFit 0 1 sa sb) f
  obtain ⟨h5l, h5u⟩ := abs_le.mp b5
  obtain ⟨hll, hlu⟩ := abs_le.mp bl
  have hdiff : |N5 - Nl| ≤ 2 * (sa + sb) * Dn := abs_le.mpr ⟨by linarith, by linarith⟩
  have hprod : (θ - θ') * (N5 - Nl) ≤ |θ - θ'| * (2 * (sa + sb) * Dn) :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg _))
  have : (1 - θ) * Nl + θ * N5 = (1 - θ') * Nl + θ' * N5 + (θ - θ') * (N5 - Nl) := by ring
  rw [this]
  nlinarith

/-- Every value between the endpoints is the growth rate of some interpolated flow. -/
theorem exists_flowMix_growth {d : MutData} (hd : d.Feasible) {sa sb : ℝ} (hsa : 1 < sa)
    (hsb : 1 < sb) {r : ℝ} (hL : twoPeakLower d sa sb ≤ r) (hU : r ≤ twoPeakUpper d sa sb) :
    ∃ θ, 0 ≤ θ ∧ θ ≤ 1 ∧ flowGrowth (d.flowMix θ) (twoPeakFit 0 1 sa sb) = r := by
  set g : ℝ → ℝ := fun θ => flowGrowth (d.flowMix θ) (twoPeakFit 0 1 sa sb)
  have hK : 0 ≤ 2 * (sa + sb) := by linarith
  have hlip : LipschitzOnWith (Real.toNNReal (2 * (sa + sb))) g (Set.Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.coe_toNNReal _ hK, Real.dist_eq, Real.dist_eq, abs_le]
    have h1 := flowMix_growth_le hd hsa hsb hx.1 hx.2 hy.1 hy.2
    have h2 := flowMix_growth_le hd hsa hsb hy.1 hy.2 hx.1 hx.2
    rw [abs_sub_comm] at h2
    simp only [g]; constructor <;> linarith
  have hg0 : g 0 = twoPeakLower d sa sb := by
    simp only [g]
    rw [show d.flowMix 0 = d.flowLift by funext i j; simp [MutData.flowMix]]
    exact flowLift_growth hd hsa hsb
  have hg1 : g 1 = twoPeakUpper d sa sb := by
    simp only [g]
    rw [show d.flowMix 1 = d.flow5 by funext i j; simp [MutData.flowMix]]
    rfl
  obtain ⟨θ, hθ, hgθ⟩ := intermediate_value_Icc zero_le_one hlip.continuousOn
    (show r ∈ Set.Icc (g 0) (g 1) by rw [hg0, hg1]; exact ⟨hL, hU⟩)
  exact ⟨θ, hθ.1, hθ.2, hgθ⟩

end TwoPeak

/-- A realizing flow gives a reversible kernel on its states of positive mass, with the same
growth rate. -/
theorem FlowRealizes.realizes {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Matrix ι ι ℝ}
    {a b : ι} {d : MutData} (hR : FlowRealizes F a b d) (hd : d.Feasible) (sa sb : ℝ) :
    ∃ (ha : 0 < flowMass F a) (hb : 0 < flowMass F b),
      Realizes d (fun i j : {i // 0 < flowMass F i} => F i j / flowMass F i)
        (fun i => flowMass F i) ⟨a, ha⟩ ⟨b, hb⟩ ∧
      twoPeakGrowth (fun i j : {i // 0 < flowMass F i} => F i j / flowMass F i)
        (fun i => flowMass F i) ⟨a, ha⟩ ⟨b, hb⟩ sa sb = flowGrowth F (twoPeakFit a b sa sb) := by
  have ha : 0 < flowMass F a := hR.mass_a ▸ hd.α_pos
  have hb : 0 < flowMass F b := hR.mass_b ▸ hd.β_pos
  refine ⟨ha, hb, ⟨⟨fun i j => div_nonneg (hR.ok.nonneg _ _) i.2.le, fun i => ?_, fun i => i.2,
    ?_, fun j => ?_⟩, fun i j => ?_, fun h => hR.ne (congrArg Subtype.val h), hR.mass_a,
    hR.mass_b, ?_, ?_, ?_⟩, ?_⟩
  · rw [← sum_div, show ∑ j : {i // 0 < flowMass F i}, F i.1 j.1 = flowMass F i.1 from
      posFlow_mass hR.ok i, div_self i.2.ne']
  · exact (sum_posMass (F := F) (fun i => flowMass F i) fun i hi =>
      le_antisymm (_root_.not_lt.mp hi) (hR.ok.mass_nonneg i)).trans hR.total
  · show ∑ i : {i // 0 < flowMass F i}, flowMass F i.1 * (F i.1 j.1 / flowMass F i.1) =
      flowMass F j.1
    rw [sum_congr rfl fun i _ => mul_div_cancel₀ _ i.2.ne']
    rw [sum_posMass (F := F) (fun i => F i j.1) fun i hi => (hR.ok.eq_zero_of_mass hi j.1).1]
    exact hR.col j.1
  · simp only [mul_div_cancel₀ _ i.2.ne', mul_div_cancel₀ _ j.2.ne']; exact hR.ok.symm _ _
  · simp only; rw [hR.flow_aa, hR.mass_a]; field_simp [hd.α_pos.ne']
  · simp only; rw [hR.flow_bb, hR.mass_b]; field_simp [hd.β_pos.ne']
  · simp only; rw [mul_div_cancel₀ _ ha.ne', hR.flow_ab]
  · have h1 : (fun i j : {i // 0 < flowMass F i} =>
        flowMass F i.1 * (F i.1 j.1 / flowMass F i.1)) = posFlow F := by
      funext i j; simp only [posFlow, mul_div_cancel₀ _ i.2.ne']
    have h2 : twoPeakFit (⟨a, ha⟩ : {i // 0 < flowMass F i}) ⟨b, hb⟩ sa sb =
        fun i => twoPeakFit a b sa sb i.1 := by
      funext i; simp only [twoPeakFit, Subtype.ext_iff]
    show flowGrowth (fun i j : {i // 0 < flowMass F i} =>
      flowMass F i.1 * (F i.1 j.1 / flowMass F i.1)) _ = _
    rw [h1, h2]; exact flowGrowth_posFlow hR.ok _


/-- **Capstone 1.** For feasible measurements and heights `sa, sb > 1`, the growth rates of finite
reversible realizations form exactly the closed interval `[L(d, s), U(d, s)]`, and every value is
already attained on at most five states. -/
theorem twoPeak_local_range {d : MutData} (hd : d.Feasible) {sa sb : ℝ} (hsa : 1 < sa)
    (hsb : 1 < sb) (r : ℝ) :
    ((∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (K : Matrix ι ι ℝ) (π : ι → ℝ) (a b : ι),
        Realizes d K π a b ∧ twoPeakGrowth K π a b sa sb = r) ↔
      twoPeakLower d sa sb ≤ r ∧ r ≤ twoPeakUpper d sa sb) ∧
    (twoPeakLower d sa sb ≤ r ∧ r ≤ twoPeakUpper d sa sb ↔
      ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (K : Matrix ι ι ℝ) (π : ι → ℝ) (a b : ι),
        Fintype.card ι ≤ 5 ∧ Realizes d K π a b ∧ twoPeakGrowth K π a b sa sb = r) := by
  have fwd : (∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (K : Matrix ι ι ℝ) (π : ι → ℝ)
      (a b : ι), Realizes d K π a b ∧ twoPeakGrowth K π a b sa sb = r) →
      twoPeakLower d sa sb ≤ r ∧ r ≤ twoPeakUpper d sa sb := by
    rintro ⟨ι, _, _, K, π, a, b, hR, rfl⟩
    exact ⟨hR.flow.lower_le hd hsa hsb, hR.flow.le_upper hd hsa hsb⟩
  have bwd : twoPeakLower d sa sb ≤ r ∧ r ≤ twoPeakUpper d sa sb →
      ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (K : Matrix ι ι ℝ) (π : ι → ℝ) (a b : ι),
        Fintype.card ι ≤ 5 ∧ Realizes d K π a b ∧ twoPeakGrowth K π a b sa sb = r := by
    rintro ⟨hL, hU⟩
    obtain ⟨θ, h0, h1, hθ⟩ := exists_flowMix_growth hd hsa hsb hL hU
    obtain ⟨ha, hb, hReal, hg⟩ := (flowMix_realizes hd h0 h1).realizes hd sa sb
    exact ⟨_, inferInstance, inferInstance, _, _, _, _,
      (Fintype.card_subtype_le _).trans (by simp), hReal, hg.trans hθ⟩
  refine ⟨⟨fwd, fun h => ?_⟩, ⟨bwd, fun ⟨ι, i1, i2, K, π, a, b, _, hR, hg⟩ =>
    fwd ⟨ι, i1, i2, K, π, a, b, hR, hg⟩⟩⟩
  obtain ⟨ι, i1, i2, K, π, a, b, _, hR, hg⟩ := bwd h
  exact ⟨ι, i1, i2, K, π, a, b, hR, hg⟩

/-! ### Strict improvement over the one-point floors -/

theorem lower_gt_rho1pt_a {d : MutData} (hd : d.Feasible) {sa sb : ℝ} (hsa : 1 < sa)
    (hsb : 1 < sb) (hq : d.qa < 1) : rho1pt d.α d.qa sa < twoPeakLower d sa sb := by
  have h3 := flow3_realizes hd
  have hβ := hd.β_pos
  have hα1 : d.α < 1 := by have := hd.c_nonneg; simp only [MutData.c] at this; linarith
  obtain ⟨v, hv, heq⟩ := two_state_attains hd.α_pos hα1 hq hsa
  have e0 := congrFun heq 0
  have e1 := congrFun heq 1
  simp [twoState, peakFitness, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.diagonal_apply] at e0 e1
  set ρ := rho1pt d.α d.qa sa
  have h1α : (1 - d.α) ≠ 0 := by linarith
  have E1 : d.α * (1 - d.qa) * sa * v 0 + ((1 - d.α) - d.α * (1 - d.qa)) * v 1 =
      ρ * (1 - d.α) * v 1 := by
    field_simp at e1; linear_combination e1
  have hv0 := hv 0
  have hv1 := hv 1
  have hρ : 0 < ρ := by
    have : 0 < ρ * v 0 := by
      rw [← e0]
      nlinarith [mul_nonneg (mul_nonneg hd.qa_nonneg (by linarith : (0 : ℝ) ≤ sa)) hv0.le,
        mul_pos (sub_pos.mpr hq) hv1]
    exact pos_of_mul_pos_left this hv0.le
  set y : Fin 3 → ℝ := ![sa * v 0, v 1, v 1]
  have hy : y = liftFn 0 1 (sa * v 0) (v 1) (v 1) := (liftFn_fin3 y).symm
  have hden : flowDen d.flow3 (twoPeakFit 0 1 sa sb) y =
      d.α * (sa * v 0) ^ 2 / sa + d.β * v 1 ^ 2 / sb + d.c * v 1 ^ 2 := by
    rw [hy, h3.den_lift]
  have hnum : flowNum d.flow3 y = v 1 * (v 1 + (sa * v 0 - v 1) * d.α) +
      (sa * v 0 - v 1) * (v 1 * d.α + (sa * v 0 - v 1) * (d.α * d.qa)) := by
    rw [hy, h3.num_lift]; ring
  have hdpos : 0 < flowDen d.flow3 (twoPeakFit 0 1 sa sb) y := by
    rw [hden]; have := hd.c_nonneg; have := hd.α_pos; positivity
  have hsa0 : sa ≠ 0 := by linarith
  have key : flowNum d.flow3 y - ρ * flowDen d.flow3 (twoPeakFit 0 1 sa sb) y =
      ρ * d.β * v 1 ^ 2 * (1 - 1 / sb) := by
    have hs : d.α * (sa * v 0) ^ 2 / sa = d.α * sa * v 0 ^ 2 := by field_simp
    rw [hnum, hden, hs, MutData.c]
    linear_combination (d.α * sa * v 0) * e0 + (v 1) * E1
  have hgap : 0 < ρ * d.β * v 1 ^ 2 * (1 - 1 / sb) := by
    have : 0 < 1 - 1 / sb := by rw [sub_pos, div_lt_one (by linarith)]; exact hsb
    positivity
  refine lt_of_lt_of_le ?_ (le_flowGrowth (h3.bdd hsa hsb) hdpos)
  rw [lt_div_iff₀ hdpos]; linarith


theorem lower_gt_rho1pt_b {d : MutData} (hd : d.Feasible) {sa sb : ℝ} (hsa : 1 < sa)
    (hsb : 1 < sb) (hq : d.qb < 1) : rho1pt d.β d.qb sb < twoPeakLower d sa sb := by
  have h3 := flow3_realizes hd
  have hα := hd.α_pos
  have hβ1 : d.β < 1 := by have := hd.c_nonneg; simp only [MutData.c] at this; linarith
  obtain ⟨v, hv, heq⟩ := two_state_attains hd.β_pos hβ1 hq hsb
  have e0 := congrFun heq 0
  have e1 := congrFun heq 1
  simp [twoState, peakFitness, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.diagonal_apply] at e0 e1
  set ρ := rho1pt d.β d.qb sb
  have h1β : (1 - d.β) ≠ 0 := by linarith
  have E1 : d.β * (1 - d.qb) * sb * v 0 + ((1 - d.β) - d.β * (1 - d.qb)) * v 1 =
      ρ * (1 - d.β) * v 1 := by
    field_simp at e1; linear_combination e1
  have hv0 := hv 0
  have hv1 := hv 1
  have hρ : 0 < ρ := by
    have : 0 < ρ * v 0 := by
      rw [← e0]
      nlinarith [mul_nonneg (mul_nonneg hd.qb_nonneg (by linarith : (0 : ℝ) ≤ sb)) hv0.le,
        mul_pos (sub_pos.mpr hq) hv1]
    exact pos_of_mul_pos_left this hv0.le
  set y : Fin 3 → ℝ := ![v 1, sb * v 0, v 1]
  have hy : y = liftFn 0 1 (v 1) (sb * v 0) (v 1) := (liftFn_fin3 y).symm
  have hden : flowDen d.flow3 (twoPeakFit 0 1 sa sb) y =
      d.α * v 1 ^ 2 / sa + d.β * (sb * v 0) ^ 2 / sb + d.c * v 1 ^ 2 := by
    rw [hy, h3.den_lift]
  have hnum : flowNum d.flow3 y = v 1 * (v 1 + (sb * v 0 - v 1) * d.β) +
      (sb * v 0 - v 1) * (v 1 * d.β + (sb * v 0 - v 1) * (d.β * d.qb)) := by
    rw [hy, h3.num_lift]; ring
  have hdpos : 0 < flowDen d.flow3 (twoPeakFit 0 1 sa sb) y := by
    rw [hden]; have := hd.c_nonneg; have := hd.β_pos; positivity
  have key : flowNum d.flow3 y - ρ * flowDen d.flow3 (twoPeakFit 0 1 sa sb) y =
      ρ * d.α * v 1 ^ 2 * (1 - 1 / sa) := by
    have hs : d.β * (sb * v 0) ^ 2 / sb = d.β * sb * v 0 ^ 2 := by field_simp
    rw [hnum, hden, hs, MutData.c]
    linear_combination (d.β * sb * v 0) * e0 + (v 1) * E1
  have hgap : 0 < ρ * d.α * v 1 ^ 2 * (1 - 1 / sa) := by
    have : 0 < 1 - 1 / sa := by rw [sub_pos, div_lt_one (by linarith)]; exact hsa
    positivity
  refine lt_of_lt_of_le ?_ (le_flowGrowth (h3.bdd hsa hsb) hdpos)
  rw [lt_div_iff₀ hdpos]; linarith

/-- **Capstone 2.** The lower endpoint strictly improves both one-point floors: at each marked
site with stay probability below `1`, `rho1pt < L(d, s)`. Charging the other peak lowers the
denominator of the optimal binary trial vector. -/
theorem twoPeak_floor_gt_onePoint {d : MutData} (hd : d.Feasible) {sa sb : ℝ} (hsa : 1 < sa)
    (hsb : 1 < sb) :
    (d.qa < 1 → rho1pt d.α d.qa sa < twoPeakLower d sa sb) ∧
    (d.qb < 1 → rho1pt d.β d.qb sb < twoPeakLower d sa sb) :=
  ⟨lower_gt_rho1pt_a hd hsa hsb, lower_gt_rho1pt_b hd hsa hsb⟩


/-! ### When the floor is attained -/

section Equality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Bilinear expansion of the numerator along a direction `e`. -/
theorem flowNum_add {F : Matrix ι ι ℝ} (hF : FlowOK F) (g e : ι → ℝ) (ε : ℝ) :
    flowNum F (fun i => g i + ε * e i) =
      flowNum F g + 2 * ε * ∑ i, ∑ k, F i k * g i * e k + ε ^ 2 * flowNum F e := by
  have hswap : ∑ i, ∑ k, F i k * e i * g k = ∑ i, ∑ k, F i k * g i * e k := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by rw [hF.symm]; ring
  have : flowNum F (fun i => g i + ε * e i) = flowNum F g + ε * ∑ i, ∑ k, F i k * g i * e k +
      ε * ∑ i, ∑ k, F i k * e i * g k + ε ^ 2 * flowNum F e := by
    simp only [flowNum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  rw [this, hswap]; ring

omit [DecidableEq ι] in
theorem flowDen_add (F : Matrix ι ι ℝ) (D g e : ι → ℝ) (ε : ℝ) :
    flowDen F D (fun i => g i + ε * e i) = flowDen F D g +
      2 * ε * ∑ i, flowMass F i * g i * e i / D i + ε ^ 2 * flowDen F D e := by
  simp only [flowDen, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

omit [Fintype ι] [DecidableEq ι] in
/-- A linear coefficient dominated by a quadratic one vanishes. -/
theorem linear_coeff_zero {G A : ℝ} (h : ∀ ε : ℝ, 2 * ε * G ≤ ε ^ 2 * A) : G = 0 := by
  set s := 1 / (|A| + 1)
  have hs : 0 < s := by positivity
  have hsA : s * A ≤ 1 := by
    have : s * |A| ≤ 1 := by
      simp only [s]; rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith
    nlinarith [le_abs_self A]
  have h1 := h (G * s)
  have : s * (G ^ 2 * (2 - s * A)) ≤ 0 := by nlinarith
  have h2 : G ^ 2 * (2 - s * A) ≤ 0 := by
    by_contra hc; push Not at hc; nlinarith [mul_pos hs hc]
  have : G ^ 2 ≤ 0 := by nlinarith [sq_nonneg G]
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg G))

/-- **Ritz condition.** If `t` bounds every Rayleigh quotient and `f` attains it, `f` solves the
flow eigen-equation. -/
theorem eigen_of_attains {F : Matrix ι ι ℝ} (hF : FlowOK F) {D f : ι → ℝ} {t : ℝ}
    (hle : ∀ g, flowNum F g ≤ t * flowDen F D g) (heq : flowNum F f = t * flowDen F D f)
    (j : ι) : ∑ k, F j k * f k = t * flowMass F j * f j / D j := by
  set e : ι → ℝ := fun i => if i = j then 1 else 0
  have hG : ∀ ε : ℝ, 2 * ε * (∑ k, F j k * f k - t * flowMass F j * f j / D j) ≤
      ε ^ 2 * (t * flowDen F D e - flowNum F e) := by
    intro ε
    have := hle (fun i => f i + ε * e i)
    rw [flowNum_add hF, flowDen_add] at this
    have h1 : ∑ i, ∑ k, F i k * f i * e k = ∑ k, F j k * f k := by
      simp only [e, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
      exact sum_congr rfl fun i _ => by rw [hF.symm]
    have h2 : ∑ i, flowMass F i * f i * e i / D i = flowMass F j * f j / D j := by
      simp only [e, mul_ite, mul_one, mul_zero, ite_div, zero_div, sum_ite_eq', mem_univ,
        ite_true]
    rw [h1, h2] at this
    have expand : t * (flowDen F D f + 2 * ε * (flowMass F j * f j / D j) +
        ε ^ 2 * flowDen F D e) - (flowNum F f + 2 * ε * ∑ k, F j k * f k + ε ^ 2 * flowNum F e) =
        ε ^ 2 * (t * flowDen F D e - flowNum F e) -
          2 * ε * (∑ k, F j k * f k - t * flowMass F j * f j / D j) +
          (t * flowDen F D f - flowNum F f) := by ring
    linarith
  have := linear_coeff_zero hG
  linarith

end Equality

/-- The row-normalized three-cell quotient `Q`. -/
noncomputable def MutData.quot3 (d : MutData) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i k => d.flow3 i k / flowMass d.flow3 i

theorem flow3_mass_two (d : MutData) : flowMass d.flow3 2 = d.c := by
  simp [flowMass, MutData.flow3, Fin.sum_univ_three]

/-- **Capstone 3.** Let `c > 0` and let `y > 0` solve the quotient eigen-equation
`Q y = L D₃⁻¹ y`. A realization attains the floor `L(d, s)` exactly when every outside state `j`
satisfies `(y a - y C)(K j a - u/c) + (y b - y C)(K j b - v/c) = 0`. Individual entrance rates
may vary, so strong lumpability is not required. -/
theorem twoPeak_floor_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {d : MutData}
    (hd : d.Feasible) {sa sb : ℝ} (hsa : 1 < sa) (hsb : 1 < sb) (hc : 0 < d.c)
    {K : Matrix ι ι ℝ} {π : ι → ℝ} {a b : ι} (hR : Realizes d K π a b) {y : Fin 3 → ℝ}
    (hy : ∀ i, 0 < y i)
    (hQy : ∀ i, ∑ k, d.quot3 i k * y k = twoPeakLower d sa sb * y i / twoPeakFit 0 1 sa sb i) :
    twoPeakGrowth K π a b sa sb = twoPeakLower d sa sb ↔
      ∀ j, j ≠ a → j ≠ b →
        (y 0 - y 2) * (K j a - d.u / d.c) + (y 1 - y 2) * (K j b - d.v / d.c) = 0 := by
  set L := twoPeakLower d sa sb
  have hF := hR.flow
  have h3 := flow3_realizes hd
  have hab := hR.ne
  have hα := hd.α_pos
  have hβ := hd.β_pos
  set F : Matrix ι ι ℝ := fun i j => π i * K i j
  set D := twoPeakFit a b sa sb
  set ŷ := liftFn a b (y 0) (y 1) (y 2)
  have hmass (i : ι) : flowMass F i = π i := by
    show ∑ j, π i * K i j = π i
    rw [← mul_sum, hR.stat.row_sum i, mul_one]
  -- The three quotient equations.
  have Q0 := hQy 0
  have Q1 := hQy 1
  have Q2 := hQy 2
  simp only [MutData.quot3, Fin.sum_univ_three, h3.mass_a, h3.mass_b, flow3_mass_two] at Q0 Q1 Q2
  simp [MutData.flow3, twoPeakFit] at Q0 Q1 Q2
  -- Rows of `K` against the lift.
  have hrow (i : ι) : ∑ k, K i k * ŷ k = y 2 + (y 0 - y 2) * K i a + (y 1 - y 2) * K i b := by
    have := sum_liftFn hab (y 0) (y 1) (y 2) (K i)
    rw [hR.stat.row_sum i, mul_one] at this
    rw [← this]; exact sum_congr rfl fun k _ => mul_comm _ _
  have hKab : K a b = d.h / d.α := by
    rw [← hR.cross, hR.law_a]; field_simp
  have hKba : K b a = d.h / d.β := by
    have := hR.rev b a
    rw [hR.law_b, hR.law_a, ← hR.law_a, hR.cross] at this
    rw [eq_div_iff hβ.ne']; linarith
  have hya : ŷ a = y 0 := by simp [ŷ, liftFn]
  have hyb : ŷ b = y 1 := by simp [ŷ, liftFn, hab.symm]
  have hyj (j : ι) (ha : j ≠ a) (hb : j ≠ b) : ŷ j = y 2 := by simp [ŷ, liftFn, ha, hb]
  have hc0 := hc.ne'
  -- The eigen-equation at the marked sites always holds.
  have eig_a : ∑ k, K a k * ŷ k = L * ŷ a / D a := by
    rw [hrow, hR.stay_a, hKab, hya]
    simp only [D, twoPeakFit, ite_true]
    rw [← Q0]; simp only [MutData.u]; field_simp; ring
  have eig_b : ∑ k, K b k * ŷ k = L * ŷ b / D b := by
    rw [hrow, hR.stay_b, hKba, hyb]
    simp only [D, twoPeakFit, hab.symm, ite_true, ite_false]
    rw [← Q1]; simp only [MutData.v]; field_simp; ring
  have eig_out (j : ι) (ha : j ≠ a) (hb : j ≠ b) :
      ∑ k, K j k * ŷ k - L * ŷ j / D j =
        (y 0 - y 2) * (K j a - d.u / d.c) + (y 1 - y 2) * (K j b - d.v / d.c) := by
    rw [hrow, hyj j ha hb]
    simp only [D, twoPeakFit, ha, hb, ite_false, div_one]
    rw [← Q2]; simp only [MutData.c] at *; field_simp; ring
  -- Kernel rows versus flow rows.
  have hflow (i : ι) : ∑ k, F i k * ŷ k = π i * ∑ k, K i k * ŷ k := by
    rw [mul_sum]; exact sum_congr rfl fun k _ => by simp only [F]; ring
  have hyp : ∀ i, 0 < ŷ i := fun i => by
    simp only [ŷ, liftFn]; split_ifs <;> exact hy _
  have hD := twoPeakFit_pos (a := a) (b := b) hsa hsb
  have hM := twoPeakFit_le (a := a) (b := b) hsa hsb
  constructor
  · intro hg j ha hb
    rw [← eig_out j ha hb, sub_eq_zero]
    have hle : ∀ g, flowNum F g ≤ L * flowDen F D g := fun g => by
      have := flowNum_le_growth hF.ok hD hM g
      rwa [show flowGrowth F D = L from hg] at this
    have hnum : flowNum F ŷ = L * flowDen F D ŷ := by
      have e3 : flowNum d.flow3 y = L * flowDen d.flow3 (twoPeakFit 0 1 sa sb) y := by
        refine flowNum_of_eigen fun i => ?_
        have := hQy i
        simp only [MutData.quot3] at this
        have hm : 0 < flowMass d.flow3 i := by
          fin_cases i
          · simp only [Fin.zero_eta]; rw [h3.mass_a]; exact hα
          · simp only [Fin.mk_one]; rw [h3.mass_b]; exact hβ
          · show 0 < flowMass d.flow3 2; rw [flow3_mass_two]; exact hc
        rw [show ∑ k, d.flow3 i k * y k =
            flowMass d.flow3 i * ∑ k, d.flow3 i k / flowMass d.flow3 i * y k by
          rw [mul_sum]; exact sum_congr rfl fun k _ => by field_simp, this]
        ring
      rw [← liftFn_fin3 y, h3.num_lift, h3.den_lift] at e3
      simp only [ŷ]
      rw [hF.num_lift, hF.den_lift]; exact e3
    have := eigen_of_attains hF.ok hle hnum j
    rw [hflow, hmass] at this
    have hπ := hR.stat.law_pos j
    field_simp at this ⊢
    nlinarith [this]
  · intro hid
    have heig : ∀ i, ∑ k, F i k * ŷ k = L * flowMass F i * ŷ i / D i := fun i => by
      rw [hflow, hmass]
      by_cases ha : i = a
      · subst ha; rw [eig_a]; ring
      by_cases hb : i = b
      · subst hb; rw [eig_b]; ring
      have := eig_out i ha hb
      rw [hid i ha hb, sub_eq_zero] at this
      rw [this]; ring
    refine le_antisymm (flowGrowth_le ⟨_, hF.den_one_pos hd hsa hsb⟩ fun g _ =>
      flowNum_le_of_pos_eigen hF.ok hyp heig g) (hF.lower_le hd hsa hsb)


/-! ### Six-cycle examples -/

/-- The five measurements `(1/6, 1/6, 1/2, 1/2, 0)` shared by both six-cycle examples. -/
noncomputable def sixData : MutData := ⟨1 / 6, 1 / 6, 1 / 2, 1 / 2, 0⟩

theorem sixData_feasible : sixData.Feasible := by
  constructor <;> simp [sixData, MutData.c, MutData.u, MutData.v] <;> norm_num

/-- The quotient eigenvector `(x, x, 1)` with `x = (1 + √17)/2` at heights `(2, 2)`. -/
theorem sixData_eigen (i : Fin 3) :
    ∑ k, sixData.flow3 i k * ![(1 + √17) / 2, (1 + √17) / 2, 1] k =
      (7 + √17) / 8 * flowMass sixData.flow3 i * ![(1 + √17) / 2, (1 + √17) / 2, 1] i /
        twoPeakFit 0 1 2 2 i := by
  have hs : √17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  fin_cases i <;>
    simp [MutData.flow3, sixData, MutData.c, MutData.u, MutData.v, flowMass, Fin.sum_univ_three,
      twoPeakFit] <;> ring_nf <;> rw [hs] <;> ring

/-- At heights `(2, 2)` the six-cycle measurements have floor `L = (7 + √17)/8`. -/
theorem sixData_lower : twoPeakLower sixData 2 2 = (7 + √17) / 8 := by
  have h3 := flow3_realizes sixData_feasible
  have hs : 0 ≤ √17 := Real.sqrt_nonneg _
  refine flowGrowth_eq_of_pos_eigen h3.ok (twoPeakFit_pos (by norm_num) (by norm_num))
    (twoPeakFit_le (by norm_num) (by norm_num)) (fun i => ?_) sixData_eigen ?_
  · have hx : 0 < (1 + √17) / 2 := by positivity
    fin_cases i
    · exact hx
    · exact hx
    · show (0 : ℝ) < 1; norm_num
  · rw [← liftFn_fin3 ![(1 + √17) / 2, (1 + √17) / 2, 1], h3.den_lift]
    simp [sixData, MutData.c]; norm_num; positivity

theorem sixData_lower_gt : (139 : ℝ) / 100 < twoPeakLower sixData 2 2 := by
  rw [sixData_lower]
  have : (412 : ℝ) / 100 < √17 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-- The lazy undirected six-cycle: stay with probability `1/2`, step to each neighbor with `1/4`. -/
noncomputable def lazySix : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j => if j = i then 1 / 2 else if j = i + 1 ∨ i = j + 1 then 1 / 4 else 0

/-- **Antipodal witness.** Marking antipodal sites `0` and `3` of the lazy six-cycle at heights
`(2, 2)` attains the floor `L = (7 + √17)/8`, although the entrance rates into `0` differ across
outside states (`1/4` from `1`, `0` from `2`). -/
theorem antipodalSix_attains_floor :
    Realizes sixData lazySix (fun _ => 1 / 6) 0 3 ∧
      twoPeakGrowth lazySix (fun _ => 1 / 6) 0 3 2 2 = twoPeakLower sixData 2 2 ∧
      twoPeakLower sixData 2 2 = (7 + √17) / 8 ∧ lazySix 1 0 = 1 / 4 ∧ lazySix 2 0 = 0 := by
  have hR : Realizes sixData lazySix (fun _ => 1 / 6) 0 3 := by
    refine ⟨⟨fun i j => ?_, fun i => ?_, fun _ => by norm_num, by simp, fun j => ?_⟩,
      fun i j => ?_, by decide, rfl, rfl, ?_, ?_, ?_⟩
    · unfold lazySix; split_ifs <;> norm_num
    · fin_cases i <;> simp [lazySix, Fin.sum_univ_six] <;> norm_num
    · fin_cases j <;> simp [lazySix, Fin.sum_univ_six] <;> norm_num
    · fin_cases i <;> fin_cases j <;> simp [lazySix]
    · simp [lazySix, sixData]
    · simp [lazySix, sixData]
    · simp [lazySix, sixData]
  have hs : 0 ≤ √17 := Real.sqrt_nonneg _
  refine ⟨hR, ?_, sixData_lower, by simp [lazySix], by simp [lazySix]⟩
  have h3 := flow3_realizes sixData_feasible
  refine (twoPeak_floor_eq_iff sixData_feasible (by norm_num) (by norm_num)
    (by simp [sixData, MutData.c]; norm_num) hR (y := ![(1 + √17) / 2, (1 + √17) / 2, 1])
    (fun i => by fin_cases i <;> simp <;> positivity) (fun i => ?_)).mpr fun j h0 h3' => ?_
  · have := sixData_eigen i
    rw [← sixData_lower] at this
    have hm : 0 < flowMass sixData.flow3 i := by
      fin_cases i <;> simp [flowMass, MutData.flow3, sixData, MutData.c, MutData.u, MutData.v,
        Fin.sum_univ_three] <;> norm_num
    simp only [MutData.quot3]
    rw [show ∑ k, sixData.flow3 i k / flowMass sixData.flow3 i *
          ![(1 + √17) / 2, (1 + √17) / 2, 1] k =
        (∑ k, sixData.flow3 i k * ![(1 + √17) / 2, (1 + √17) / 2, 1] k) /
          flowMass sixData.flow3 i by
      rw [sum_div]; exact sum_congr rfl fun k _ => by ring, this]
    field_simp
  · fin_cases j <;> simp_all [lazySix, sixData, MutData.c, MutData.u, MutData.v] <;> ring

/-- The lazy directed six-cycle: stay or advance, each with probability `1/2`. -/
noncomputable def lazyDirectedSix : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j => if j = i ∨ j = i + 1 then 1 / 2 else 0

/-- **Capstone 4.** Reversibility carries the floor. The lazy directed six-cycle with uniform
stationary law, marked at `0` and `2` with heights `(2, 2)`, matches the five measurements of the
undirected cycle, yet `K * diagonal D` has a positive eigenvector whose eigenvalue, a root of
`4 ρ³ - 8 ρ² + 5 ρ - 2` in `(1.34, 1.35)`, lies below the reversible floor `(7 + √17)/8 > 1.39`. -/
theorem directedSix_breaks_twoPeak_floor :
    StationaryKernel lazyDirectedSix (fun _ => 1 / 6) ∧
      ¬Reversible lazyDirectedSix (fun _ => 1 / 6) ∧
      (1 / 6 : ℝ) = sixData.α ∧ (1 / 6 : ℝ) = sixData.β ∧ lazyDirectedSix 0 0 = sixData.qa ∧
      lazyDirectedSix 2 2 = sixData.qb ∧ 1 / 6 * lazyDirectedSix 0 2 = sixData.h ∧
      twoPeakLower sixData 2 2 = (7 + √17) / 8 ∧
      ∃ (ρ : ℝ) (v : Fin 6 → ℝ), (∀ i, 0 < v i) ∧
        (lazyDirectedSix * diagonal (twoPeakFit 0 2 2 2)) *ᵥ v = ρ • v ∧
        4 * ρ ^ 3 - 8 * ρ ^ 2 + 5 * ρ - 2 = 0 ∧ 134 / 100 < ρ ∧ ρ < 135 / 100 ∧
        ρ < twoPeakLower sixData 2 2 := by
  refine ⟨⟨fun i j => ?_, fun i => ?_, fun _ => by norm_num, by simp, fun j => ?_⟩,
    fun h => ?_, rfl, rfl, by simp [lazyDirectedSix, sixData], by simp [lazyDirectedSix, sixData],
    by simp [lazyDirectedSix, sixData], sixData_lower, ?_⟩
  · unfold lazyDirectedSix; split_ifs <;> norm_num
  · fin_cases i <;> simp [lazyDirectedSix, Fin.sum_univ_six] <;> norm_num
  · fin_cases j <;> simp [lazyDirectedSix, Fin.sum_univ_six] <;> norm_num
  · have := h 0 1; simp [lazyDirectedSix] at this
  set f : ℝ → ℝ := fun x => 4 * x ^ 3 - 8 * x ^ 2 + 5 * x - 2
  have hcont : ContinuousOn f (Set.Icc (134 / 100) (135 / 100)) := by fun_prop
  obtain ⟨ρ, ⟨hρ1, hρ2⟩, hρ⟩ := intermediate_value_Ioo (by norm_num) hcont
    (show (0 : ℝ) ∈ Set.Ioo (f (134 / 100)) (f (135 / 100)) by simp only [f]; norm_num)
  simp only [f] at hρ
  have hr : 0 < ρ - 1 := by linarith
  have hr2 : 0 < 2 * ρ - 1 := by linarith
  refine ⟨ρ, ![1, 2 * ρ - 2, (2 * ρ - 1) * (ρ - 1), 2 * (ρ - 1) ^ 2 * (2 * ρ - 1),
    2 * (ρ - 1) ^ 2 * (2 * ρ - 1) ^ 2, 2 * (ρ - 1) ^ 2 * (2 * ρ - 1) ^ 3], fun i => ?_, ?_, hρ,
    hρ1, hρ2, by linarith [sixData_lower_gt]⟩
  · fin_cases i
    · show (0 : ℝ) < 1; norm_num
    · show 0 < 2 * ρ - 2; linarith
    · show 0 < (2 * ρ - 1) * (ρ - 1); positivity
    · show 0 < 2 * (ρ - 1) ^ 2 * (2 * ρ - 1); positivity
    · show 0 < 2 * (ρ - 1) ^ 2 * (2 * ρ - 1) ^ 2; positivity
    · show 0 < 2 * (ρ - 1) ^ 2 * (2 * ρ - 1) ^ 3; positivity
  · ext i
    fin_cases i <;>
      simp [lazyDirectedSix, twoPeakFit, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
        Matrix.mul_apply, Matrix.diagonal_apply] <;>
      first | ring1 |
        linear_combination (-((ρ - 1) * (2 * ρ - 1) ^ 2 + 1)) * hρ

/-! ### Several marked sites -/

/-- Mutation measurements at `k` marked sites, taken before fitness is assigned: the masses
`α i = π (P i)` and the marked flow block `F i j = π (P i) K (P i) (P j)`. -/
structure BlockData (k : ℕ) where
  α : Fin k → ℝ
  F : Matrix (Fin k) (Fin k) ℝ

namespace BlockData

variable {k : ℕ}

/-- Mass outside the marked sites. -/
def c (d : BlockData k) : ℝ := 1 - ∑ i, d.α i

/-- Flow from marked site `i` to the outside. -/
def u (d : BlockData k) (i : Fin k) : ℝ := d.α i - ∑ j, d.F i j

/-- The holding mass `c - ∑ u i`. -/
def e (d : BlockData k) : ℝ := d.c - ∑ i, d.u i

/-- Exact feasibility of the block measurements. -/
structure Feasible (d : BlockData k) : Prop where
  α_pos : ∀ i, 0 < d.α i
  F_nonneg : ∀ i j, 0 ≤ d.F i j
  F_symm : ∀ i j, d.F i j = d.F j i
  u_nonneg : ∀ i, 0 ≤ d.u i
  u_le : ∑ i, d.u i ≤ d.c

theorem Feasible.e_nonneg {d : BlockData k} (hd : d.Feasible) : 0 ≤ d.e := by
  have := hd.u_le; simp only [e]; linarith

theorem Feasible.c_nonneg {d : BlockData k} (hd : d.Feasible) : 0 ≤ d.c :=
  (sum_nonneg fun i _ => hd.u_nonneg i).trans hd.u_le

end BlockData

section Block

variable {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Block fitness: height `s i` at `P i` and `1` elsewhere. -/
def blockFit (P : Fin k ↪ ι) (s : Fin k → ℝ) (x : ι) : ℝ :=
  1 + ∑ i, if P i = x then s i - 1 else 0

/-- The indicator of the marked sites. -/
def markInd (P : Fin k ↪ ι) (x : ι) : ℝ := ∑ i, if P i = x then 1 else 0

/-- The marked lift: `x i` at `P i` and `z` elsewhere. -/
def blockLift (P : Fin k ↪ ι) (x : Fin k → ℝ) (z : ℝ) (y : ι) : ℝ :=
  z + ∑ i, if P i = y then x i - z else 0

omit [Fintype ι] in
theorem sum_ite_emb (P : Fin k ↪ ι) (a : Fin k → ℝ) (i : Fin k) :
    ∑ j, (if P j = P i then a j else 0) = a i := by
  simp [P.injective.eq_iff]

omit [Fintype ι] in
theorem sum_ite_off {P : Fin k ↪ ι} {x : ι} (h : ∀ i, P i ≠ x) (a : Fin k → ℝ) :
    ∑ j, (if P j = x then a j else 0) = 0 := by
  simp [h]

theorem sum_mark (P : Fin k ↪ ι) (a : Fin k → ℝ) (w : ι → ℝ) :
    ∑ x, (∑ i, if P i = x then a i else 0) * w x = ∑ i, a i * w (P i) := by
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp [sum_ite_eq]

omit [Fintype ι] in
/-- Every site is marked or not. -/
theorem mark_cases (P : Fin k ↪ ι) (x : ι) : (∃ i, P i = x) ∨ ∀ i, P i ≠ x := by
  by_cases h : ∃ i, P i = x
  · exact Or.inl h
  · push Not at h; exact Or.inr h

omit [Fintype ι] in
theorem blockFit_pos {P : Fin k ↪ ι} {s : Fin k → ℝ} (hs : ∀ i, 1 < s i) (x : ι) :
    0 < blockFit P s x := by
  have : 0 ≤ ∑ i, if P i = x then s i - 1 else 0 :=
    sum_nonneg fun i _ => by split_ifs <;> linarith [hs i]
  unfold blockFit; linarith

omit [Fintype ι] in
theorem blockFit_le {P : Fin k ↪ ι} {s : Fin k → ℝ} (hs : ∀ i, 1 < s i) (x : ι) :
    blockFit P s x ≤ 1 + ∑ i, (s i - 1) := by
  unfold blockFit
  have := sum_le_sum fun i (_ : i ∈ univ) =>
    (show (if P i = x then s i - 1 else 0) ≤ s i - 1 by split_ifs <;> linarith [hs i])
  linarith

/-- A flow realizes the block measurements at the marked sites `P`. -/
structure BlockFlow (G : Matrix ι ι ℝ) (P : Fin k ↪ ι) (d : BlockData k) : Prop where
  ok : FlowOK G
  total : ∑ x, flowMass G x = 1
  mass : ∀ i, flowMass G (P i) = d.α i
  block : ∀ i j, G (P i) (P j) = d.F i j

/-- A reversible kernel with positive stationary law realizing the block measurements. -/
structure BlockRealizes (d : BlockData k) (K : Matrix ι ι ℝ) (π : ι → ℝ) (P : Fin k ↪ ι) :
    Prop where
  stat : StationaryKernel K π
  rev : Reversible K π
  law : ∀ i, π (P i) = d.α i
  flow : ∀ i j, π (P i) * K (P i) (P j) = d.F i j

/-- The growth rate of `K * diagonal D` for the block fitness, as the reversible variational
maximum. -/
noncomputable def blockGrowth (K : Matrix ι ι ℝ) (π : ι → ℝ) (P : Fin k ↪ ι) (s : Fin k → ℝ) :
    ℝ :=
  flowGrowth (fun x y => π x * K x y) (blockFit P s)

omit [DecidableEq ι] in
theorem BlockRealizes.toFlow {d : BlockData k} {K : Matrix ι ι ℝ} {π : ι → ℝ} {P : Fin k ↪ ι}
    (h : BlockRealizes d K π P) : BlockFlow (fun x y => π x * K x y) P d := by
  have hm (x : ι) : flowMass (fun x y => π x * K x y) x = π x := by
    show ∑ y, π x * K x y = π x
    rw [← mul_sum, h.stat.row_sum x, mul_one]
  refine ⟨⟨fun x y => mul_nonneg (h.stat.law_pos x).le (h.stat.nonneg x y), h.rev⟩, ?_,
    fun i => ?_, h.flow⟩
  · simp only [hm]; exact h.stat.law_sum
  · rw [hm, h.law]

omit [DecidableEq ι] in
theorem BlockFlow.col {G : Matrix ι ι ℝ} {P : Fin k ↪ ι} {d : BlockData k}
    (hR : BlockFlow G P d) (x : ι) : ∑ y, G y x = flowMass G x := by
  rw [flowMass]; exact sum_congr rfl fun y _ => hR.ok.symm y x

theorem sum_blockLift (P : Fin k ↪ ι) (x : Fin k → ℝ) (z : ℝ) (w : ι → ℝ) :
    ∑ y, blockLift P x z y * w y = z * ∑ y, w y + ∑ i, (x i - z) * w (P i) := by
  simp only [blockLift, add_mul, sum_add_distrib, ← mul_sum, sum_mark]

/-- The Rayleigh numerator of a marked lift depends only on the block measurements. -/
theorem BlockFlow.num_lift {G : Matrix ι ι ℝ} {P : Fin k ↪ ι} {d : BlockData k}
    (hR : BlockFlow G P d) (x : Fin k → ℝ) (z : ℝ) :
    flowNum G (blockLift P x z) = z * (z + ∑ i, (x i - z) * d.α i) +
      ∑ j, (x j - z) * (z * d.α j + ∑ i, (x i - z) * d.F i j) := by
  have hrow (y : ι) : ∑ w, G y w * blockLift P x z y * blockLift P x z w =
      blockLift P x z y * (z * flowMass G y + ∑ j, (x j - z) * G y (P j)) := by
    rw [flowMass, ← sum_blockLift, mul_sum]
    exact sum_congr rfl fun w _ => by ring
  rw [flowNum]
  simp only [hrow, mul_add, sum_add_distrib, mul_sum]
  have e1 : ∑ y, blockLift P x z y * (z * flowMass G y) =
      z * ∑ y, blockLift P x z y * flowMass G y := by
    rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
  have e2 : ∑ y, ∑ j, blockLift P x z y * ((x j - z) * G y (P j)) =
      ∑ j, (x j - z) * ∑ y, blockLift P x z y * G y (P j) := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by ring
  rw [e1, e2, sum_blockLift, hR.total]
  simp only [hR.mass, sum_blockLift, hR.col, hR.block]
  simp only [mul_add, mul_sum, sum_add_distrib]
  ring

/-- The Rayleigh denominator of a marked lift. -/
theorem BlockFlow.den_lift {G : Matrix ι ι ℝ} {P : Fin k ↪ ι} {d : BlockData k}
    (hR : BlockFlow G P d) (s x : Fin k → ℝ) (z : ℝ) :
    flowDen G (blockFit P s) (blockLift P x z) = ∑ i, d.α i * x i ^ 2 / s i + d.c * z ^ 2 := by
  have hpt (y : ι) : flowMass G y * blockLift P x z y ^ 2 / blockFit P s y =
      blockLift P (fun i => x i ^ 2 / s i) (z ^ 2) y * flowMass G y := by
    rcases mark_cases P y with ⟨i, rfl⟩ | h
    · simp only [blockLift, blockFit, sum_ite_emb]; ring_nf
    · simp only [blockLift, blockFit, sum_ite_off h]; ring
  rw [flowDen]; simp only [hpt]
  rw [sum_blockLift, hR.total]
  simp only [hR.mass, BlockData.c]
  have : ∑ i, (x i ^ 2 / s i - z ^ 2) * d.α i =
      ∑ i, d.α i * x i ^ 2 / s i - z ^ 2 * ∑ i, d.α i := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [this]; ring

/-- The bound `1 + ∑ (s i - 1)` on the block fitness. -/
def fitBound (s : Fin k → ℝ) : ℝ := 1 + ∑ i, (s i - 1)

theorem one_le_fitBound {s : Fin k → ℝ} (hs : ∀ i, 1 < s i) : 1 ≤ fitBound s := by
  have := sum_nonneg fun i (_ : i ∈ univ) => (sub_pos.2 (hs i)).le
  unfold fitBound; linarith

theorem BlockFlow.bdd {G : Matrix ι ι ℝ} {P : Fin k ↪ ι} {d : BlockData k}
    (hR : BlockFlow G P d) {s : Fin k → ℝ} (hs : ∀ i, 1 < s i) :
    BddAbove (rayleighSet G (blockFit P s)) :=
  bddAbove_rayleighSet hR.ok (blockFit_pos hs) (blockFit_le hs)

/-- The all-ones lift has denominator in `[1 / fitBound s, 1]`. -/
theorem BlockFlow.den_one {G : Matrix ι ι ℝ} {P : Fin k ↪ ι} {d : BlockData k}
    (hR : BlockFlow G P d) (hd : d.Feasible) {s : Fin k → ℝ} (hs : ∀ i, 1 < s i) :
    0 < flowDen G (blockFit P s) (blockLift P (fun _ => 1) 1) ∧
      flowDen G (blockFit P s) (blockLift P (fun _ => 1) 1) ≤ 1 := by
  rw [hR.den_lift]
  have hM := one_le_fitBound hs
  have hc := hd.c_nonneg
  have htot : ∑ i, d.α i + d.c = 1 := by simp [BlockData.c]
  constructor
  · have h1 : ∀ i ∈ univ, d.α i / fitBound s ≤ d.α i * 1 ^ 2 / s i := fun i _ => by
      rw [one_pow, mul_one]
      exact div_le_div_of_nonneg_left (hd.α_pos i).le (by linarith [hs i])
        (by
          have := single_le_sum (f := fun j => s j - 1) (fun j _ => (sub_pos.2 (hs j)).le)
            (mem_univ i)
          unfold fitBound; linarith)
    have h2 : d.c / fitBound s ≤ d.c * 1 ^ 2 := by
      rw [one_pow, mul_one]; exact div_le_self hc hM
    have h3 : 0 < (∑ i, d.α i + d.c) / fitBound s := by rw [htot]; positivity
    rw [add_div, sum_div] at h3
    linarith [sum_le_sum h1]
  · have h1 : ∀ i ∈ univ, d.α i * 1 ^ 2 / s i ≤ d.α i := fun i _ => by
      rw [one_pow, mul_one]; exact div_le_self (hd.α_pos i).le (hs i).le
    linarith [sum_le_sum h1]

/-- Every realizing flow grows at least as fast as `1`. -/
theorem BlockFlow.one_le {G : Matrix ι ι ℝ} {P : Fin k ↪ ι} {d : BlockData k}
    (hR : BlockFlow G P d) (hd : d.Feasible) {s : Fin k → ℝ} (hs : ∀ i, 1 < s i) :
    1 ≤ flowGrowth G (blockFit P s) := by
  obtain ⟨hpos, hle⟩ := hR.den_one hd hs
  refine le_trans ?_ (le_flowGrowth (hR.bdd hs) hpos)
  rw [hR.num_lift, le_div_iff₀ hpos]
  simp only [sub_self, zero_mul, sum_const_zero, add_zero, mul_one]
  linarith

/-- The marked sites `some i` of the quotient. -/
def someEmb (k : ℕ) : Fin k ↪ Option (Fin k) := ⟨some, Option.some_injective _⟩

/-- The `(k + 1)`-cell quotient flow: the marked block `F`, outside flows `u i` and holding mass
`e` on the outside cell `none`. -/
def BlockData.flowQ (d : BlockData k) : Matrix (Option (Fin k)) (Option (Fin k)) ℝ :=
  fun x y => match x, y with
    | some i, some j => d.F i j
    | some i, none => d.u i
    | none, some j => d.u j
    | none, none => d.e

theorem flowQ_mass (d : BlockData k) :
    flowMass d.flowQ none = d.c ∧ ∀ i, flowMass d.flowQ (some i) = d.α i := by
  refine ⟨?_, fun i => ?_⟩
  · simp [flowMass, Fintype.sum_option, BlockData.flowQ, BlockData.e]
  · simp [flowMass, Fintype.sum_option, BlockData.flowQ, BlockData.u]

theorem flowQ_realizes {d : BlockData k} (hd : d.Feasible) : BlockFlow d.flowQ (someEmb k) d := by
  obtain ⟨hn, hs⟩ := flowQ_mass d
  refine ⟨⟨fun x y => ?_, fun x y => ?_⟩, ?_, hs, fun i j => rfl⟩
  · rcases x with _ | i <;> rcases y with _ | j <;> simp only [BlockData.flowQ]
    exacts [hd.e_nonneg, hd.u_nonneg j, hd.u_nonneg i, hd.F_nonneg i j]
  · rcases x with _ | i <;> rcases y with _ | j <;> simp only [BlockData.flowQ]
    exact hd.F_symm i j
  · rw [Fintype.sum_option, hn]; simp only [hs, BlockData.c]; ring

theorem blockLift_option (f : Option (Fin k) → ℝ) :
    blockLift (someEmb k) (fun i => f (some i)) (f none) = f := by
  funext y
  rcases y with _ | i
  · simp [blockLift, someEmb]
  · simp [blockLift, someEmb]

/-- The lower endpoint `L(d, s)`: the growth rate of the quotient flow. -/
noncomputable def blockLower (d : BlockData k) (s : Fin k → ℝ) : ℝ :=
  flowGrowth d.flowQ (blockFit (someEmb k) s)

/-- **Lower endpoint.** Every realizing flow has growth at least `L(d, s)`. -/
theorem BlockFlow.lower_le {G : Matrix ι ι ℝ} {P : Fin k ↪ ι} {d : BlockData k}
    (hR : BlockFlow G P d) (hd : d.Feasible) {s : Fin k → ℝ} (hs : ∀ i, 1 < s i) :
    blockLower d s ≤ flowGrowth G (blockFit P s) := by
  have hQ := flowQ_realizes hd
  refine csSup_le ⟨_, _, (hQ.den_one hd hs).1, rfl⟩ ?_
  rintro r ⟨f, hf, rfl⟩
  rw [← blockLift_option f] at hf ⊢
  rw [hQ.den_lift, ← hR.den_lift] at hf
  rw [hQ.num_lift, hQ.den_lift, ← hR.num_lift, ← hR.den_lift]
  exact le_flowGrowth (hR.bdd hs) hf

/-- **Upper certificate.** If the block form
`B(x) = ∑ F i j x i x j + ∑ u i x i² / t - t ∑ α i x i² / s i` is nonpositive, every realizing
flow satisfies `∑ G f f ≤ t ∑ m f² / D`. -/
theorem BlockFlow.num_le_of_B {G : Matrix ι ι ℝ} {P : Fin k ↪ ι} {d : BlockData k}
    (hR : BlockFlow G P d) {s : Fin k → ℝ} {t : ℝ} (ht : 1 ≤ t)
    (hB : ∀ x : Fin k → ℝ, ∑ i, ∑ j, d.F i j * x i * x j + ∑ i, d.u i * x i ^ 2 / t -
      t * ∑ i, d.α i * x i ^ 2 / s i ≤ 0)
    (f : ι → ℝ) : flowNum G f ≤ t * flowDen G (blockFit P s) f := by
  set p := markInd P
  have hp : ∀ y, p y = 0 ∨ p y = 1 := fun y => by
    rcases mark_cases P y with ⟨i, rfl⟩ | h
    · right; simp only [p, markInd]; exact sum_ite_emb P (fun _ => 1) i
    · left; simp only [p, markInd]; exact sum_ite_off h _
  have hpsum (g : ι → ℝ) : ∑ y, p y * g y = ∑ i, g (P i) := by
    simp only [p, markInd]; rw [sum_mark]; simp
  set E : ι → ι → ℝ := fun i j => G i j * f i * f j - t * (1 - p i) * G i j * f i ^ 2
  set W : ι → ι → ℝ := fun i j =>
    p i * p j * G i j * f i * f j + p i * (1 - p j) * G i j * f i ^ 2 / t
  have hEW : ∑ i, ∑ j, E i j ≤ ∑ i, ∑ j, W i j := by
    have h2 : ∑ i, ∑ j, (E i j + E j i) ≤ ∑ i, ∑ j, (W i j + W j i) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => by
        simp only [E, W]; rw [hR.ok.symm j i]
        exact pair_term_le (hp i) (hp j) (hR.ok.nonneg i j) ht
    simp only [sum_add_distrib] at h2
    rw [sum_comm (f := fun i j => E j i), sum_comm (f := fun i j => W j i)] at h2
    linarith
  have hEval : ∑ i, ∑ j, E i j =
      flowNum G f - t * ∑ i, ∑ j, (1 - p i) * G i j * f i ^ 2 := by
    simp only [E, sum_sub_distrib, flowNum, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hrow (y : ι) : ∑ w, W y w = p y * (∑ j, G y (P j) * f y * f (P j) +
      f y ^ 2 / t * (flowMass G y - ∑ j, G y (P j))) := by
    have h1 := hpsum (fun w => G y w * f y * f w)
    have h2 := hpsum (fun w => G y w)
    simp only [W]
    have : ∑ w, (p y * p w * G y w * f y * f w + p y * (1 - p w) * G y w * f y ^ 2 / t) =
        p y * (∑ w, p w * (G y w * f y * f w) +
          f y ^ 2 / t * (∑ w, G y w - ∑ w, p w * G y w)) := by
      rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun w _ => by ring
    rw [this, h1, h2, ← flowMass]
  have hWval : ∑ i, ∑ j, W i j = ∑ i, ∑ j, d.F i j * f (P i) * f (P j) +
      ∑ i, d.u i * f (P i) ^ 2 / t := by
    simp only [hrow]
    rw [hpsum]
    simp only [hR.block, hR.mass, BlockData.u, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hDen : flowDen G (blockFit P s) f = ∑ i, d.α i * f (P i) ^ 2 / s i +
      ∑ i, ∑ j, (1 - p i) * G i j * f i ^ 2 := by
    have hpt (y : ι) : flowMass G y * f y ^ 2 / blockFit P s y =
        p y * (flowMass G y * f y ^ 2 / blockFit P s y) +
          ∑ w, (1 - p y) * G y w * f y ^ 2 := by
      rw [show ∑ w, (1 - p y) * G y w * f y ^ 2 = (1 - p y) * flowMass G y * f y ^ 2 by
        rw [flowMass, mul_sum, sum_mul]]
      rcases mark_cases P y with ⟨i, rfl⟩ | h
      · simp only [p, markInd, sum_ite_emb]; ring
      · simp only [p, markInd, blockFit, sum_ite_off h]; ring
    rw [flowDen, sum_congr rfl fun y _ => hpt y, sum_add_distrib, hpsum]
    simp only [blockFit, sum_ite_emb, hR.mass]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  have := hB (fun i => f (P i))
  rw [hDen]
  nlinarith

/-! ### The upper kernel `H` and the lifted quotient on `2k + 1` states -/

/-- The marked sites `inl i` of the `2k + 1` states. -/
def inlEmb (k : ℕ) : Fin k ↪ Fin k ⊕ Option (Fin k) := ⟨Sum.inl, Sum.inl_injective⟩

/-- Outside masses: `u i` at the private state `some i`, `e` at the holding state `none`. -/
def BlockData.om (d : BlockData k) : Option (Fin k) → ℝ
  | some i => d.u i
  | none => d.e

/-- The upper endpoint flow `H`: the marked block, a private return state of mass `u i` for each
marked site and a holding state of mass `e`. -/
def BlockData.flowH (d : BlockData k) :
    Matrix (Fin k ⊕ Option (Fin k)) (Fin k ⊕ Option (Fin k)) ℝ :=
  fun x y => match x, y with
    | .inl i, .inl j => d.F i j
    | .inl i, .inr o => if o = some i then d.u i else 0
    | .inr o, .inl j => if o = some j then d.u j else 0
    | .inr o, .inr o' => if o = none then (if o' = none then d.e else 0) else 0

/-- The quotient lifted to the states of `H`: transitions into the outside are spread by
conditional stationary mass. -/
noncomputable def BlockData.flowLift (d : BlockData k) :
    Matrix (Fin k ⊕ Option (Fin k)) (Fin k ⊕ Option (Fin k)) ℝ :=
  fun x y => match x, y with
    | .inl i, .inl j => d.F i j
    | .inl i, .inr o => d.u i * d.om o / d.c
    | .inr o, .inl j => d.om o * d.u j / d.c
    | .inr o, .inr o' => d.e * d.om o * d.om o' / d.c ^ 2

theorem BlockData.sum_om (d : BlockData k) : ∑ o, d.om o = d.c := by
  simp [Fintype.sum_option, om, e]

theorem BlockData.Feasible.om_nonneg {d : BlockData k} (hd : d.Feasible) (o : Option (Fin k)) :
    0 ≤ d.om o := by
  rcases o with _ | i
  exacts [hd.e_nonneg, hd.u_nonneg i]

/-- A nonnegative part of the outside mass survives division by `c`. -/
theorem BlockData.Feasible.mul_c_div {d : BlockData k} (hd : d.Feasible) {a : ℝ} (ha : 0 ≤ a)
    (hac : a ≤ d.c) : a * d.c / d.c = a := by
  rcases hd.c_nonneg.eq_or_lt with h | h
  · have : a = 0 := le_antisymm (h ▸ hac) ha
    simp [this]
  · field_simp

theorem BlockData.Feasible.om_le {d : BlockData k} (hd : d.Feasible) (o : Option (Fin k)) :
    d.om o ≤ d.c := by
  rw [← d.sum_om]
  exact single_le_sum (fun o _ => hd.om_nonneg o) (mem_univ o)

theorem BlockData.Feasible.u_le_c {d : BlockData k} (hd : d.Feasible) (i : Fin k) :
    d.u i ≤ d.c := hd.om_le (some i)

/-- The common masses of `H` and the lifted quotient. -/
def BlockData.massS (d : BlockData k) : Fin k ⊕ Option (Fin k) → ℝ
  | .inl i => d.α i
  | .inr o => d.om o

theorem flowH_mass (d : BlockData k) (x : Fin k ⊕ Option (Fin k)) :
    flowMass d.flowH x = d.massS x := by
  rcases x with i | o
  · simp [flowMass, Fintype.sum_sum_type, BlockData.flowH, BlockData.massS]
    simp only [BlockData.u]; ring
  · rcases o with _ | i <;>
      simp [flowMass, Fintype.sum_sum_type, BlockData.flowH, BlockData.massS, BlockData.om]

theorem blockFlowLift_mass {d : BlockData k} (hd : d.Feasible) (x : Fin k ⊕ Option (Fin k)) :
    flowMass d.flowLift x = d.massS x := by
  rcases x with i | o
  · have : ∑ o, d.u i * d.om o / d.c = d.u i * d.c / d.c := by
      rw [← d.sum_om, mul_sum, sum_div]
    rw [flowMass, Fintype.sum_sum_type]
    simp only [BlockData.flowLift, BlockData.massS]
    rw [this, hd.mul_c_div (hd.u_nonneg i) (hd.u_le_c i)]
    simp only [BlockData.u]; ring
  · have : ∑ j, d.om o * d.u j / d.c + ∑ o', d.e * d.om o * d.om o' / d.c ^ 2 =
        d.om o * d.c / d.c := by
      have h1 : ∑ j, d.om o * d.u j / d.c = d.om o * (∑ j, d.u j) / d.c := by
        rw [mul_sum, sum_div]
      have h2 : ∑ o', d.e * d.om o * d.om o' / d.c ^ 2 = d.om o * (d.e * d.c / d.c) / d.c := by
        rw [show ∑ o', d.e * d.om o * d.om o' / d.c ^ 2 =
          d.e * d.om o * (∑ o', d.om o') / d.c ^ 2 by rw [mul_sum, sum_div], d.sum_om]
        ring
      rw [h1, h2, hd.mul_c_div hd.e_nonneg (hd.om_le none)]
      simp only [BlockData.e]; ring
    rw [flowMass, Fintype.sum_sum_type]
    simp only [BlockData.flowLift, BlockData.massS]
    rw [this, hd.mul_c_div (hd.om_nonneg o) (hd.om_le o)]

theorem massS_total (d : BlockData k) : ∑ x, d.massS x = 1 := by
  simp [Fintype.sum_sum_type, BlockData.massS, d.sum_om, BlockData.c]

theorem flowH_realizes {d : BlockData k} (hd : d.Feasible) : BlockFlow d.flowH (inlEmb k) d := by
  refine ⟨⟨fun x y => ?_, fun x y => ?_⟩, ?_, fun i => ?_, fun i j => rfl⟩
  · rcases x with i | o <;> rcases y with j | o' <;> simp only [BlockData.flowH]
    · exact hd.F_nonneg i j
    · split_ifs; exacts [hd.u_nonneg i, le_rfl]
    · split_ifs; exacts [hd.u_nonneg j, le_rfl]
    · split_ifs; exacts [hd.e_nonneg, le_rfl, le_rfl]
  · rcases x with i | o <;> rcases y with j | o' <;> simp only [BlockData.flowH] <;>
      first | exact hd.F_symm i j | rfl | (split_ifs <;> simp_all)
  · simp only [flowH_mass]; exact massS_total d
  · rw [flowH_mass]; rfl

theorem blockFlowLift_realizes {d : BlockData k} (hd : d.Feasible) :
    BlockFlow d.flowLift (inlEmb k) d := by
  have hc := hd.c_nonneg
  refine ⟨⟨fun x y => ?_, fun x y => ?_⟩, ?_, fun i => ?_, fun i j => rfl⟩
  · have := hd.e_nonneg
    rcases x with i | o <;> rcases y with j | o' <;> simp only [BlockData.flowLift]
    · exact hd.F_nonneg i j
    · have := hd.u_nonneg i; have := hd.om_nonneg o'; positivity
    · have := hd.u_nonneg j; have := hd.om_nonneg o; positivity
    · have := hd.om_nonneg o; have := hd.om_nonneg o'; positivity
  · rcases x with i | o <;> rcases y with j | o' <;> simp only [BlockData.flowLift]
    · exact hd.F_symm i j
    · ring
    · ring
    · ring
  · simp only [blockFlowLift_mass hd]; exact massS_total d
  · rw [blockFlowLift_mass hd]; rfl

theorem blockFit_inl (s : Fin k → ℝ) (i : Fin k) : blockFit (inlEmb k) s (.inl i) = s i := by
  simp [blockFit, inlEmb]

theorem blockFit_inr (s : Fin k → ℝ) (o : Option (Fin k)) :
    blockFit (inlEmb k) s (.inr o) = 1 := by
  simp [blockFit, inlEmb]

/-- The Rayleigh denominator on the `2k + 1` states. -/
theorem den_S {d : BlockData k} {G : Matrix (Fin k ⊕ Option (Fin k)) (Fin k ⊕ Option (Fin k)) ℝ}
    (hG : ∀ x, flowMass G x = d.massS x) (s : Fin k → ℝ) (g : Fin k ⊕ Option (Fin k) → ℝ) :
    flowDen G (blockFit (inlEmb k) s) g =
      ∑ i, d.α i * g (.inl i) ^ 2 / s i + ∑ o, d.om o * g (.inr o) ^ 2 := by
  simp [flowDen, Fintype.sum_sum_type, hG, BlockData.massS, blockFit_inl, blockFit_inr]

/-- The upper endpoint `U(d, s)`: the growth rate of `H`. -/
noncomputable def blockUpper (d : BlockData k) (s : Fin k → ℝ) : ℝ :=
  flowGrowth d.flowH (blockFit (inlEmb k) s)

/-- At `t = U` the block form `B` is nonpositive: it is the shifted quadratic form of `H` at the
extension `x i / t` to the private states and `0` to the holding state. -/
theorem block_upper_B {d : BlockData k} (hd : d.Feasible) {s : Fin k → ℝ} (hs : ∀ i, 1 < s i)
    (x : Fin k → ℝ) :
    ∑ i, ∑ j, d.F i j * x i * x j + ∑ i, d.u i * x i ^ 2 / blockUpper d s -
      blockUpper d s * ∑ i, d.α i * x i ^ 2 / s i ≤ 0 := by
  have hH := flowH_realizes hd
  set U := blockUpper d s
  have hU : 1 ≤ U := hH.one_le hd hs
  set g : Fin k ⊕ Option (Fin k) → ℝ := Sum.elim x fun o => o.elim 0 fun i => x i / U
  have hle := flowNum_le_growth hH.ok (blockFit_pos (P := inlEmb k) hs) (blockFit_le hs) g
  have hnum : flowNum d.flowH g = ∑ i, ∑ j, d.F i j * x i * x j + 2 * ∑ i, d.u i * x i ^ 2 / U := by
    simp [flowNum, Fintype.sum_sum_type, Fintype.sum_option, BlockData.flowH, g, mul_sum]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [den_S (flowH_mass d), hnum, show flowGrowth d.flowH (blockFit (inlEmb k) s) = U from rfl]
    at hle
  have hden : ∑ o, d.om o * g (.inr o) ^ 2 = ∑ i, d.u i * x i ^ 2 / U ^ 2 := by
    simp [Fintype.sum_option, g, BlockData.om, div_pow, mul_div_assoc]
  simp only [g, Sum.elim_inl] at hle
  rw [hden] at hle
  have hU0 : U ≠ 0 := by positivity
  have e1 : U * ∑ i, d.u i * x i ^ 2 / U ^ 2 = ∑ i, d.u i * x i ^ 2 / U := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by field_simp
  nlinarith

/-- **Upper endpoint.** Every realizing flow has growth at most `U(d, s)`. -/
theorem BlockFlow.le_upper {G : Matrix ι ι ℝ} {P : Fin k ↪ ι} {d : BlockData k}
    (hR : BlockFlow G P d) (hd : d.Feasible) {s : Fin k → ℝ} (hs : ∀ i, 1 < s i) :
    flowGrowth G (blockFit P s) ≤ blockUpper d s :=
  flowGrowth_le ⟨_, (hR.den_one hd hs).1⟩ fun f _ =>
    hR.num_le_of_B ((flowH_realizes hd).one_le hd hs) (block_upper_B hd hs) f

theorem num_flowQ (d : BlockData k) (y : Option (Fin k) → ℝ) :
    flowNum d.flowQ y = ∑ i, ∑ j, d.F i j * y (some i) * y (some j) +
      ∑ j, d.u j * y none * y (some j) + ∑ i, d.u i * y (some i) * y none +
      d.e * y none * y none := by
  simp only [flowNum, Fintype.sum_option, BlockData.flowQ, sum_add_distrib]
  ring

theorem num_flowLift (d : BlockData k) (g : Fin k ⊕ Option (Fin k) → ℝ) :
    flowNum d.flowLift g = ∑ i, ∑ j, d.F i j * g (.inl i) * g (.inl j) +
      ∑ i, ∑ o, d.u i * d.om o / d.c * g (.inl i) * g (.inr o) +
      ∑ o, ∑ j, d.om o * d.u j / d.c * g (.inr o) * g (.inl j) +
      ∑ o, ∑ o', d.e * d.om o * d.om o' / d.c ^ 2 * g (.inr o) * g (.inr o') := by
  simp only [flowNum, Fintype.sum_sum_type, BlockData.flowLift, sum_add_distrib]
  ring

/-- The lifted quotient has growth exactly `L(d, s)`: it acts on cell-constant vectors as the
quotient, and its outside fluctuations only add denominator. -/
theorem blockFlowLift_growth {d : BlockData k} (hd : d.Feasible) {s : Fin k → ℝ}
    (hs : ∀ i, 1 < s i) : flowGrowth d.flowLift (blockFit (inlEmb k) s) = blockLower d s := by
  have hl := blockFlowLift_realizes hd
  have hQ := flowQ_realizes hd
  refine le_antisymm (flowGrowth_le ⟨_, (hl.den_one hd hs).1⟩ fun g _ => ?_)
    (hl.lower_le hd hs)
  have hL : 0 ≤ blockLower d s := zero_le_one.trans (hQ.one_le hd hs)
  set S := ∑ o, d.om o * g (.inr o)
  set y : Option (Fin k) → ℝ := fun o => o.elim (S / d.c) fun i => g (.inl i)
  have hnum : flowNum d.flowLift g = flowNum d.flowQ y := by
    rw [num_flowLift, num_flowQ]
    have e1 : ∑ i, ∑ o, d.u i * d.om o / d.c * g (.inl i) * g (.inr o) =
        ∑ i, d.u i * y (some i) * y none := by
      refine sum_congr rfl fun i _ => ?_
      simp only [y, Option.elim, S, mul_sum, sum_div]
      exact sum_congr rfl fun o _ => by ring
    have e2 : ∑ o, ∑ j, d.om o * d.u j / d.c * g (.inr o) * g (.inl j) =
        ∑ j, d.u j * y none * y (some j) := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      simp only [y, Option.elim, S, mul_sum, sum_div, sum_mul]
      exact sum_congr rfl fun o _ => by ring
    have e3 : ∑ o, ∑ o', d.e * d.om o * d.om o' / d.c ^ 2 * g (.inr o) * g (.inr o') =
        d.e * y none * y none := by
      simp only [y, Option.elim, S, sum_div, mul_sum, sum_mul]
      exact sum_congr rfl fun o _ => sum_congr rfl fun o' _ => by ring
    rw [e1, e2, e3]
    simp only [y, Option.elim]
    ring
  have hden : flowDen d.flowQ (blockFit (someEmb k) s) y ≤
      flowDen d.flowLift (blockFit (inlEmb k) s) g := by
    rw [den_S (blockFlowLift_mass hd), ← blockLift_option y, hQ.den_lift]
    simp only [y, Option.elim]
    have key : d.c * (S / d.c) ^ 2 ≤ ∑ o, d.om o * g (.inr o) ^ 2 := by
      have hr : 0 ≤ ∑ o, d.om o * g (.inr o) ^ 2 :=
        sum_nonneg fun o _ => mul_nonneg (hd.om_nonneg o) (sq_nonneg _)
      rcases hd.c_nonneg.eq_or_lt with hc | hc
      · rw [← hc]; simpa using hr
      · have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := fun o => d.om o * g (.inr o))
          (f := d.om) (g := fun o => d.om o * g (.inr o) ^ 2)
          (fun o _ => hd.om_nonneg o)
          (fun o _ => mul_nonneg (hd.om_nonneg o) (sq_nonneg _)) (fun o _ => by ring_nf; rfl)
        rw [d.sum_om] at cs
        rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
    linarith
  rw [hnum]
  calc flowNum d.flowQ y ≤ blockLower d s * flowDen d.flowQ (blockFit (someEmb k) s) y :=
        flowNum_le_growth hQ.ok (blockFit_pos hs) (blockFit_le hs) y
    _ ≤ _ := mul_le_mul_of_nonneg_left hden hL

/-- The convex interpolation `(1 - θ) Q_lift + θ H`. -/
noncomputable def BlockData.flowMix (d : BlockData k) (θ : ℝ) :
    Matrix (Fin k ⊕ Option (Fin k)) (Fin k ⊕ Option (Fin k)) ℝ :=
  fun x y => (1 - θ) * d.flowLift x y + θ * d.flowH x y

theorem blockMix_mass {d : BlockData k} (hd : d.Feasible) (θ : ℝ) (x : Fin k ⊕ Option (Fin k)) :
    flowMass (d.flowMix θ) x = d.massS x := by
  simp only [flowMass, BlockData.flowMix, sum_add_distrib, ← mul_sum]
  rw [show ∑ y, d.flowLift x y = flowMass d.flowLift x from rfl, blockFlowLift_mass hd,
    show ∑ y, d.flowH x y = flowMass d.flowH x from rfl, flowH_mass]
  ring

theorem blockMix_realizes {d : BlockData k} (hd : d.Feasible) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    BlockFlow (d.flowMix θ) (inlEmb k) d := by
  have hl := blockFlowLift_realizes hd
  have hH := flowH_realizes hd
  refine ⟨⟨fun x y => ?_, fun x y => ?_⟩, ?_, fun i => ?_, fun i j => ?_⟩
  · exact add_nonneg (mul_nonneg (by linarith) (hl.ok.nonneg x y))
      (mul_nonneg h0 (hH.ok.nonneg x y))
  · simp only [BlockData.flowMix, hl.ok.symm x y, hH.ok.symm x y]
  · simp only [blockMix_mass hd]; exact massS_total d
  · rw [blockMix_mass hd]; rfl
  · simp only [BlockData.flowMix, inlEmb, Function.Embedding.coeFn_mk, BlockData.flowLift,
      BlockData.flowH]; ring

/-- The growth rate along the interpolation is Lipschitz in `θ`. -/
theorem blockMix_growth_le {d : BlockData k} (hd : d.Feasible) {s : Fin k → ℝ}
    (hs : ∀ i, 1 < s i) {θ θ' : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (h0' : 0 ≤ θ') (h1' : θ' ≤ 1) :
    flowGrowth (d.flowMix θ) (blockFit (inlEmb k) s) ≤
      flowGrowth (d.flowMix θ') (blockFit (inlEmb k) s) + 2 * fitBound s * |θ - θ'| := by
  have hR := blockMix_realizes hd h0 h1
  have hR' := blockMix_realizes hd h0' h1'
  have hl := blockFlowLift_realizes hd
  have hH := flowH_realizes hd
  have hD := blockFit_pos (P := inlEmb k) hs
  have hM : ∀ x, blockFit (inlEmb k) s x ≤ fitBound s := blockFit_le hs
  refine flowGrowth_le ⟨_, (hR.den_one hd hs).1⟩ fun f _ => ?_
  have hmass (θ : ℝ) : ∀ x, flowMass (d.flowMix θ) x = flowMass d.flowH x := fun x => by
    rw [blockMix_mass hd, flowH_mass]
  have hd1 := flowDen_congr (hmass θ) (blockFit (inlEmb k) s) f
  have hd2 := flowDen_congr (hmass θ') (blockFit (inlEmb k) s) f
  have hdl := flowDen_congr (fun x => (blockFlowLift_mass hd x).trans (flowH_mass d x).symm)
    (blockFit (inlEmb k) s) f
  have b5 := abs_flowNum_le hH.ok hD hM f
  have bl := abs_flowNum_le hl.ok hD hM f
  have hθ' := flowNum_le_growth hR'.ok hD hM f
  have hmix (θ : ℝ) : flowNum (d.flowMix θ) f =
      (1 - θ) * flowNum d.flowLift f + θ * flowNum d.flowH f := by
    simp only [flowNum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      simp only [BlockData.flowMix]; ring
  rw [hmix] at hθ' ⊢
  rw [hd1]; rw [hd2] at hθ'; rw [hdl] at bl
  set N5 := flowNum d.flowH f
  set Nl := flowNum d.flowLift f
  set Dn := flowDen d.flowH (blockFit (inlEmb k) s) f
  obtain ⟨h5l, h5u⟩ := abs_le.mp b5
  obtain ⟨hll, hlu⟩ := abs_le.mp bl
  have hdiff : |N5 - Nl| ≤ 2 * fitBound s * Dn := abs_le.mpr ⟨by linarith, by linarith⟩
  have hprod : (θ - θ') * (N5 - Nl) ≤ |θ - θ'| * (2 * fitBound s * Dn) :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg _))
  have : (1 - θ) * Nl + θ * N5 = (1 - θ') * Nl + θ' * N5 + (θ - θ') * (N5 - Nl) := by ring
  rw [this]
  nlinarith

/-- Every value between the endpoints is the growth rate of some interpolated flow. -/
theorem exists_blockMix_growth {d : BlockData k} (hd : d.Feasible) {s : Fin k → ℝ}
    (hs : ∀ i, 1 < s i) {r : ℝ} (hL : blockLower d s ≤ r) (hU : r ≤ blockUpper d s) :
    ∃ θ, 0 ≤ θ ∧ θ ≤ 1 ∧ flowGrowth (d.flowMix θ) (blockFit (inlEmb k) s) = r := by
  set g : ℝ → ℝ := fun θ => flowGrowth (d.flowMix θ) (blockFit (inlEmb k) s)
  have hK : 0 ≤ 2 * fitBound s := by linarith [one_le_fitBound hs]
  have hlip : LipschitzOnWith (Real.toNNReal (2 * fitBound s)) g (Set.Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.coe_toNNReal _ hK, Real.dist_eq, Real.dist_eq, abs_le]
    have h1 := blockMix_growth_le hd hs hx.1 hx.2 hy.1 hy.2
    have h2 := blockMix_growth_le hd hs hy.1 hy.2 hx.1 hx.2
    rw [abs_sub_comm] at h2
    simp only [g]; constructor <;> linarith
  have hg0 : g 0 = blockLower d s := by
    simp only [g]
    rw [show d.flowMix 0 = d.flowLift by funext x y; simp [BlockData.flowMix]]
    exact blockFlowLift_growth hd hs
  have hg1 : g 1 = blockUpper d s := by
    simp only [g]
    rw [show d.flowMix 1 = d.flowH by funext x y; simp [BlockData.flowMix]]
    rfl
  obtain ⟨θ, hθ, hgθ⟩ := intermediate_value_Icc zero_le_one hlip.continuousOn
    (show r ∈ Set.Icc (g 0) (g 1) by rw [hg0, hg1]; exact ⟨hL, hU⟩)
  exact ⟨θ, hθ.1, hθ.2, hgθ⟩

/-- A realizing flow gives a reversible kernel on its states of positive mass, with the same
growth rate. -/
theorem BlockFlow.realizes {G : Matrix ι ι ℝ} {P : Fin k ↪ ι} {d : BlockData k}
    (hR : BlockFlow G P d) (hd : d.Feasible) (s : Fin k → ℝ) :
    ∃ P' : Fin k ↪ {x // 0 < flowMass G x},
      BlockRealizes d (fun x y : {x // 0 < flowMass G x} => G x y / flowMass G x)
        (fun x => flowMass G x) P' ∧
      blockGrowth (fun x y : {x // 0 < flowMass G x} => G x y / flowMass G x)
        (fun x => flowMass G x) P' s = flowGrowth G (blockFit P s) := by
  have hpos (i : Fin k) : 0 < flowMass G (P i) := hR.mass i ▸ hd.α_pos i
  let P' : Fin k ↪ {x // 0 < flowMass G x} :=
    ⟨fun i => ⟨P i, hpos i⟩, fun i j h => P.injective (congrArg Subtype.val h)⟩
  refine ⟨P', ⟨⟨fun x y => div_nonneg (hR.ok.nonneg _ _) x.2.le, fun x => ?_, fun x => x.2,
    ?_, fun y => ?_⟩, fun x y => ?_, fun i => hR.mass i, fun i j => ?_⟩, ?_⟩
  · rw [← sum_div, show ∑ y : {x // 0 < flowMass G x}, G x.1 y.1 = flowMass G x.1 from
      posFlow_mass hR.ok x, div_self x.2.ne']
  · exact (sum_posMass (F := G) (fun x => flowMass G x) fun x hx =>
      le_antisymm (_root_.not_lt.mp hx) (hR.ok.mass_nonneg x)).trans hR.total
  · show ∑ x : {x // 0 < flowMass G x}, flowMass G x.1 * (G x.1 y.1 / flowMass G x.1) =
      flowMass G y.1
    rw [sum_congr rfl fun x _ => mul_div_cancel₀ _ x.2.ne']
    rw [sum_posMass (F := G) (fun x => G x y.1) fun x hx => (hR.ok.eq_zero_of_mass hx y.1).1]
    exact hR.col y.1
  · simp only [mul_div_cancel₀ _ x.2.ne', mul_div_cancel₀ _ y.2.ne']; exact hR.ok.symm _ _
  · show flowMass G (P i) * (G (P i) (P j) / flowMass G (P i)) = d.F i j
    rw [mul_div_cancel₀ _ (hpos i).ne', hR.block]
  · have h1 : (fun x y : {x // 0 < flowMass G x} =>
        flowMass G x.1 * (G x.1 y.1 / flowMass G x.1)) = posFlow G := by
      funext x y; simp only [posFlow, mul_div_cancel₀ _ x.2.ne']
    have h2 : blockFit P' s = fun x => blockFit P s x.1 := by
      funext x; simp only [blockFit, Subtype.ext_iff]; rfl
    show flowGrowth (fun x y : {x // 0 < flowMass G x} =>
      flowMass G x.1 * (G x.1 y.1 / flowMass G x.1)) _ = _
    rw [h1, h2]; exact flowGrowth_posFlow hR.ok _

/-- **Capstone.** For feasible block measurements at `k` marked sites and heights `s i > 1`, the
growth rates of finite reversible realizations form exactly the closed interval
`[L(d, s), U(d, s)]`, and every value is already attained on at most `2k + 1` states. -/
theorem kPeak_local_range {d : BlockData k} (hd : d.Feasible) {s : Fin k → ℝ}
    (hs : ∀ i, 1 < s i) (r : ℝ) :
    ((∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (K : Matrix ι ι ℝ) (π : ι → ℝ)
        (P : Fin k ↪ ι), BlockRealizes d K π P ∧ blockGrowth K π P s = r) ↔
      blockLower d s ≤ r ∧ r ≤ blockUpper d s) ∧
    (blockLower d s ≤ r ∧ r ≤ blockUpper d s ↔
      ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (K : Matrix ι ι ℝ) (π : ι → ℝ)
        (P : Fin k ↪ ι), Fintype.card ι ≤ 2 * k + 1 ∧ BlockRealizes d K π P ∧
          blockGrowth K π P s = r) := by
  have fwd : (∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (K : Matrix ι ι ℝ) (π : ι → ℝ)
      (P : Fin k ↪ ι), BlockRealizes d K π P ∧ blockGrowth K π P s = r) →
      blockLower d s ≤ r ∧ r ≤ blockUpper d s := by
    rintro ⟨ι, _, _, K, π, P, hR, rfl⟩
    exact ⟨hR.toFlow.lower_le hd hs, hR.toFlow.le_upper hd hs⟩
  have bwd : blockLower d s ≤ r ∧ r ≤ blockUpper d s →
      ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (K : Matrix ι ι ℝ) (π : ι → ℝ)
        (P : Fin k ↪ ι), Fintype.card ι ≤ 2 * k + 1 ∧ BlockRealizes d K π P ∧
          blockGrowth K π P s = r := by
    rintro ⟨hL, hU⟩
    obtain ⟨θ, h0, h1, hθ⟩ := exists_blockMix_growth hd hs hL hU
    obtain ⟨P', hReal, hg⟩ := (blockMix_realizes hd h0 h1).realizes hd s
    refine ⟨_, inferInstance, inferInstance, _, _, P', ?_, hReal, hg.trans hθ⟩
    refine (Fintype.card_subtype_le _).trans ?_
    simp [Fintype.card_sum, Fintype.card_option]; omega
  refine ⟨⟨fwd, fun h => ?_⟩, ⟨bwd, fun ⟨ι, i1, i2, K, π, P, _, hR, hg⟩ =>
    fwd ⟨ι, i1, i2, K, π, P, hR, hg⟩⟩⟩
  obtain ⟨ι, i1, i2, K, π, P, _, hR, hg⟩ := bwd h
  exact ⟨ι, i1, i2, K, π, P, hR, hg⟩

end Block

end Minimal.Selection
