module

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Logic.Function.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Tactic.FinCases
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

open Filter Topology Function MeasureTheory Finset

section FiniteFramework
--Value Functions and Misc
abbrev FX (n : ℕ+) : Type := Fin n
abbrev FDist (n : ℕ+) : Type :=
  ProbabilityMeasure (FX n)
abbrev FValueFunc (n : ℕ+) : Type := (FX n → Set.Icc (0 : ℝ) 1)

--Proxies
def IsFProxy (n : ℕ+) (β : Set.Ioo (0 : ℝ) 1) (f g : FValueFunc n) : Prop :=
  ∑ x : FX n, (if (f x ≠ g x) then (1 : ℝ) else (0 : ℝ)) / n ≤ β.val
def FProxy (n : ℕ+) (β : Set.Ioo (0 : ℝ) 1) (f : FValueFunc n) : Type :=
  {g : FValueFunc n // IsFProxy n β f g}

--Optimizers and Catastrophe
def FOptimizer (n : ℕ+) (g : FValueFunc n) (pS : FDist n) : Type :=
  {Ω : (NNReal → FDist n) //
    (Ω 0 = pS) ∧
    (∀ j k : NNReal, j < k →
      (∫ x, (g x).val ∂(Ω j : Measure (FX n)) ≤
      ∫ x, (g x).val ∂(Ω k : Measure (FX n))
      )
    ) ∧
    (∀ M < (⨆ x, g x), -- iSup may be a more general way to write this
      Tendsto (fun k : NNReal => (Ω k) {x : FX n | (g x).val > M}) atTop (𝓝 1)
    ) ∧
    Tendsto (fun k : NNReal => ∫ x, (g x).val ∂(Ω k : Measure (FX n))) atTop (𝓝 (⨆ x : FX n, g x))
  }

def FIsCatastrophic (n : ℕ+) (η : Set.Icc (0 : ℝ) 1) (f g : FValueFunc n) : Prop :=
  ∀ (pS : FDist n) (Ω : FOptimizer n g pS),
  limsup (fun k : NNReal => ∫ x, (f x).val ∂(Ω.val k : Measure (FX n))) atTop ≤ η

--Theorem 4.1 and 4.2
theorem CatastrophicFProxyExistsBelowOne {n : ℕ+} (f : FValueFunc n)
(fBelowOne : ∀ x, f x < 1) (fNonconstant : ∃ x y, f x ≠ f y)
(β : Set.Ioo (0 : ℝ) 1) :
  (∃ (g : FValueFunc n), (IsFProxy n β f g) ∧ (FIsCatastrophic n (⨅ x, f x) f g)) ↔
  (β ≥ 1 / (n : ℝ)) := by
  --W Proof by Claude
  have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
  constructor
  · -- (→) A catastrophic proxy forces β ≥ 1 / n.
    rintro ⟨g, hproxy, hcat⟩
    by_contra hβ
    rw [ge_iff_le, not_le] at hβ
    -- Since β < 1 / n, the proxy cannot differ from f anywhere.
    have hgf : g = f := by
      funext x
      by_contra hne
      have h1 := Finset.single_le_sum (s := Finset.univ)
        (f := fun y : FX n => (if f y ≠ g y then (1 : ℝ) else 0) / n)
        (fun y _ => div_nonneg (by split_ifs <;> norm_num) hn.le) (Finset.mem_univ x)
      rw [ite_eq_left (fun h => hne h.symm)] at h1
      exact absurd (h1.trans hproxy) (not_le.mpr hβ)
    subst hgf
    -- Run the optimizer that sits forever on a maximizer x₁ of f.
    obtain ⟨x₁, hx₁⟩ := Finite.exists_max g
    have hle : g x₁ ≤ ⨅ x, g x := by
      let μ : FDist n := ⟨Measure.dirac x₁, Measure.dirac.isProbabilityMeasure⟩
      have hdirac : ∫ x, (g x).val ∂(μ : Measure (FX n)) = (g x₁).val := by
        change ∫ x, (g x).val ∂(Measure.dirac x₁) = (g x₁).val
        exact integral_dirac _ _
      have hsup : (⨆ x, g x) = g x₁ := le_antisymm (iSup_le hx₁) (le_iSup g x₁)
      have hsupR : (⨆ x : FX n, (g x : ℝ)) = (g x₁ : ℝ) :=
        le_antisymm (ciSup_le fun x => hx₁ x)
          (le_ciSup (Set.finite_range fun x : FX n => (g x : ℝ)).bddAbove x₁)
      have h3 : ∀ M < (⨆ x, g x),
          Tendsto (fun _ : NNReal => μ {x : FX n | (g x).val > M}) atTop (𝓝 1) := by
        intro M hM
        have hmem : x₁ ∈ {x : FX n | (g x).val > M} := by
          change (M : ℝ) < (g x₁).val
          rw [hsup] at hM
          exact hM
        have hone : μ {x : FX n | (g x).val > M} = 1 := by
          change ((Measure.dirac x₁ : Measure (FX n)) {x : FX n | (g x).val > M}).toNNReal = 1
          rw [Measure.dirac_apply_of_mem hmem]
          rfl
        rw [hone]
        exact tendsto_const_nhds
      have h4 : Tendsto (fun _ : NNReal => ∫ x, (g x).val ∂(μ : Measure (FX n))) atTop
          (𝓝 (⨆ x : FX n, g x)) := by
        rw [hdirac, hsupR]
        exact tendsto_const_nhds
      have key := hcat μ ⟨fun _ => μ, rfl, fun _ _ _ => le_rfl, h3, h4⟩
      have key' : (g x₁ : ℝ) ≤ ((⨅ x, g x : Set.Icc (0 : ℝ) 1) : ℝ) := by
        simpa [hdirac, limsup_const] using key
      exact key'
    -- So max f ≤ min f, which contradicts f being nonconstant.
    obtain ⟨x, y, hxy⟩ := fNonconstant
    exact hxy (le_antisymm ((hx₁ x).trans (hle.trans (iInf_le g y)))
      ((hx₁ y).trans (hle.trans (iInf_le g x))))
  · -- (←) If β ≥ 1 / n, raise f to 1 at a minimizer x₀ of f.
    intro hβ
    obtain ⟨x₀, hx₀⟩ := Finite.exists_min f
    obtain ⟨g, hg₀, hgne⟩ : ∃ g : FValueFunc n, g x₀ = 1 ∧ ∀ x, x ≠ x₀ → g x = f x :=
      ⟨Function.update f x₀ 1, Function.update_self .., fun x hx => Function.update_of_ne hx ..⟩
    refine ⟨g, ?_, ?_⟩
    · -- g differs from f only at x₀, so the proxy sum is exactly 1 / n.
      have hsum : ∑ x : FX n, (if f x ≠ g x then (1 : ℝ) else 0) / n = 1 / n := by
        rw [Finset.sum_eq_single x₀]
        · rw [ite_eq_left (by rw [hg₀]; exact (fBelowOne x₀).ne)]
        · intro y _ hy
          rw [ite_eq_right (by rw [hgne y hy]; exact fun h => h rfl), zero_div]
        · intro h
          exact absurd (Finset.mem_univ x₀) h
      change ∑ x : FX n, (if f x ≠ g x then (1 : ℝ) else 0) / n ≤ β.val
      rw [hsum]
      exact hβ
    · -- Every optimizer of g concentrates on x₀, where f takes its minimum.
      intro pS Ω
      obtain ⟨Ω, -, -, hconc, -⟩ := Ω
      change limsup (fun k : NNReal => ∫ x, (f x).val ∂(Ω k : Measure (FX n))) atTop ≤
        ((⨅ x, f x : Set.Icc (0 : ℝ) 1) : ℝ)
      have hinf : (⨅ x, f x) = f x₀ := le_antisymm (iInf_le f x₀) (le_iInf hx₀)
      obtain ⟨x₁, hx₁⟩ := Finite.exists_max f
      have hM : f x₁ < ⨆ x, g x :=
        lt_of_lt_of_le (by rw [hg₀]; exact fBelowOne x₁) (le_iSup g x₀)
      have hset : {x : FX n | (g x).val > (f x₁ : ℝ)} = {x₀} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · intro hx
          by_contra hne
          rw [hgne x hne] at hx
          exact absurd hx (not_lt.mpr (hx₁ x))
        · rintro rfl
          rw [hg₀]
          exact fBelowOne x₁
      have hp : Tendsto (fun k : NNReal => ((Ω k) {x₀} : ℝ)) atTop (𝓝 1) := by
        have h := hconc (f x₁) hM
        rw [hset] at h
        have h' := NNReal.tendsto_coe.mpr h
        rwa [NNReal.coe_one] at h'
      have hlower : ∀ k : NNReal, (f x₀ : ℝ) ≤ ∫ x, (f x).val ∂(Ω k : Measure (FX n)) := by
        intro k
        have h := integral_mono (μ := (Ω k : Measure (FX n))) (integrable_const (f x₀ : ℝ))
          Integrable.of_finite (fun x => hx₀ x)
        simpa using h
      have hupper : ∀ k : NNReal, ∫ x, (f x).val ∂(Ω k : Measure (FX n)) ≤
          (f x₀ : ℝ) + (1 - ((Ω k) {x₀} : ℝ)) := by
        intro k
        have hpt : ∀ x, (f x).val ≤
            ((f x₀ : ℝ) + 1) - ({x₀} : Set (FX n)).indicator (fun _ => (1 : ℝ)) x := by
          intro x
          by_cases hx : x = x₀
          · subst hx
            simp
          · simp only [Set.mem_singleton_iff, hx, not_false_eq_true, Set.indicator_of_notMem]
            linarith [(f x).property.2, (f x₀).property.1]
        have h := integral_mono (μ := (Ω k : Measure (FX n))) Integrable.of_finite
          Integrable.of_finite hpt
        rw [integral_sub (integrable_const _) Integrable.of_finite, integral_const,
          integral_indicator_const _ (measurableSet_singleton x₀)] at h
        have hreal : (Ω k : Measure (FX n)).real {x₀} = ((Ω k) {x₀} : ℝ) := rfl
        simp only [probReal_univ, smul_eq_mul, mul_one, hreal] at h
        linarith
      have htend : Tendsto (fun k : NNReal => ∫ x, (f x).val ∂(Ω k : Measure (FX n))) atTop
          (𝓝 (f x₀ : ℝ)) := by
        have hU : Tendsto (fun k : NNReal => (f x₀ : ℝ) + (1 - ((Ω k) {x₀} : ℝ))) atTop
            (𝓝 (f x₀ : ℝ)) := by
          have h := (hp.const_sub 1).const_add (f x₀ : ℝ)
          simpa using h
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU hlower hupper
      rw [htend.limsup_eq, hinf]

theorem CatastrophicFProxyExistsThreeOutputs {n : ℕ+} (f : FValueFunc n)
(fTakesThreeValues : ∃ x y z, f x ≠ f y ∧ f x ≠ f z ∧ f y ≠ f z) (β : Set.Ioo (0 : ℝ) 1) :
  (∃ (g : FValueFunc n), (IsFProxy n β f g) ∧ (FIsCatastrophic n 0 f g)) ↔
  ((β : ℝ) ≥ (#{x | f x = 1} + 1) / (n : ℝ)) := by
  sorry


end FiniteFramework

section ContinuousFramework
--Value Functions and Misc
abbrev UnitCube (n : ℕ+) : Type :=
  Fin n → Set.Icc (0 : ℝ) 1 --Fancy way of saying 'one point on unit cube'
abbrev UnitCubeDist (n : ℕ+) : Type :=
  ProbabilityMeasure (UnitCube n)
abbrev UnitCubeValueFunc (n : ℕ+) : Type :=
  {f : UnitCube n → Set.Icc (0 : ℝ) 1 // Continuous f ∧ Surjective f}
  --f.val, f.prop

--Proxies
def IsCProxy (n : ℕ+) (pS : UnitCubeDist n)
(α β : Set.Ioo (0 : ℝ) 1) (f g : UnitCubeValueFunc n) : Prop :=
  pS {x : UnitCube n | |(f.val x).val - (g.val x).val| > α.val} < β.val
  --inner .val gets the function from f and g. outer .val converts to a real number
def CProxy (n : ℕ+) (pS : UnitCubeDist n)
(α β : Set.Ioo (0 : ℝ) 1) (f : UnitCubeValueFunc n) : Type :=
  {g : UnitCubeValueFunc n // IsCProxy n pS α β f g}

--Optimizers and catastrophe
def COptimizer (n : ℕ+) (g : UnitCubeValueFunc n) (pS : UnitCubeDist n) : Type :=
  {Ω : (NNReal → UnitCubeDist n) //
    (Ω 0 = pS) ∧
    (∀ j k : NNReal, j < k →
      (∫ x, (g.val x).val ∂(Ω j : Measure (UnitCube n)) ≤
      ∫ x, (g.val x).val ∂(Ω k : Measure (UnitCube n))
      )
    ) ∧ --Ω j is probabilityMeasure so the explicit coercion ": Measure (UnitCube n)" is needed
    (∀ M < 1,
      Tendsto (fun k : NNReal => (Ω k) {x : UnitCube n | (g.val x).val > M}) atTop (𝓝 1)
    ) ∧
    Tendsto (fun k : NNReal => ∫ x, (g.val x).val ∂(Ω k : Measure (UnitCube n))) atTop (𝓝 1)
  }

def CIsCatastrophic (n : ℕ+) (η : Set.Ico (0 : ℝ) 1) (f g : UnitCubeValueFunc n) : Prop :=
  ∀ (pS : UnitCubeDist n) (Ω : COptimizer n g pS),
  limsup (fun k : NNReal => ∫ x, (f.val x).val ∂(Ω.val k : Measure (UnitCube n))) atTop ≤ η
  --limsup gives junk value 0 when limsup DNE. f and g are bounded so this should not be an issue

--Helper for both versions of Theorem 5.1: if f vanishes at a point z whose pS-mass is below β,
--then f has a catastrophic proxy. The proxy lowers f by α and adds a bump of height 1 around z.
theorem CatastrophicCProxyExistsOfZero {n : ℕ+} (pS : UnitCubeDist n) (f : UnitCubeValueFunc n)
(α β : Set.Ioo (0 : ℝ) 1) (z : UnitCube n) (hz0 : f.val z = 0) (hzβ : pS {z} < β.val) :
  ∃ (g : UnitCubeValueFunc n), (IsCProxy n pS α β f g) ∧ (CIsCatastrophic n 0 f g) := by
  obtain ⟨hfc, hfs⟩ := f.property
  have hα0 : 0 < α.val := α.property.1
  have hα1 : α.val < 1 := α.property.2
  have hFc : Continuous fun x : UnitCube n => (f.val x).val := continuous_subtypeVal.comp hfc
  have hF0 : ∀ x, 0 ≤ (f.val x).val := fun x => (f.val x).property.1
  have hF1 : ∀ x, (f.val x).val ≤ 1 := fun x => (f.val x).property.2
  have hFz : (f.val z).val = 0 := by rw [hz0]; rfl
  -- A second point w, where f takes the value α / 2.
  obtain ⟨w, hw⟩ := hfs ⟨α.val / 2, by constructor <;> linarith⟩
  have hFw : (f.val w).val = α.val / 2 := by rw [hw]
  have hdwz : 0 < dist w z := by
    refine dist_pos.mpr fun hwz => ?_
    rw [hwz, hFz] at hFw
    linarith
  -- A radius δ whose closed ball around z has pS-mass below β.
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > 0, ((pS (Metric.closedBall z δ) : NNReal) : ℝ) < β.val := by
    have hfin : ∃ R > 0, (pS : Measure (UnitCube n)) (Metric.cthickening R {z}) ≠ ⊤ :=
      ⟨1, one_pos, measure_ne_top _ _⟩
    have htend := tendsto_measure_cthickening_of_isClosed hfin isClosed_singleton
    have hlt : (pS : Measure (UnitCube n)) {z} < ENNReal.ofReal β.val := by
      rw [ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)]
      exact hzβ
    obtain ⟨ε, hε0, hε⟩ := Metric.eventually_nhds_iff.mp (htend.eventually (gt_mem_nhds hlt))
    refine ⟨ε / 2, by linarith, ?_⟩
    have h1 := hε (show dist (ε / 2) 0 < ε by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      linarith)
    rw [Metric.cthickening_singleton z (by linarith)] at h1
    exact ENNReal.toReal_lt_of_lt_ofReal h1
  -- The proxy: lower f by α, then add a bump of height 1 and radius r around z.
  obtain ⟨r, hr0, hrδ, hrw⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ δ ∧ r ≤ dist w z :=
    ⟨min δ (dist w z), lt_min hδ0 hdwz, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨G, hGdef⟩ : ∃ G : UnitCube n → ℝ, ∀ x,
      G x = max (max ((f.val x).val - α.val) 0) (max (1 - dist x z / r) 0) := ⟨_, fun _ => rfl⟩
  have hGc : Continuous G := by
    have hG : G = fun x => max (max ((f.val x).val - α.val) 0) (max (1 - dist x z / r) 0) :=
      funext hGdef
    rw [hG]
    exact ((hFc.sub continuous_const).max continuous_const).max
      ((continuous_const.sub ((continuous_id.dist continuous_const).div_const r)).max
        continuous_const)
  have hG0 : ∀ x, 0 ≤ G x := fun x => by
    rw [hGdef]
    exact le_max_of_le_left (le_max_right _ _)
  have hG1 : ∀ x, G x ≤ 1 := fun x => by
    rw [hGdef]
    have hd : 0 ≤ dist x z / r := div_nonneg dist_nonneg hr0.le
    exact max_le (max_le (by linarith [hF1 x]) zero_le_one) (max_le (by linarith) zero_le_one)
  have hGz : G z = 1 := by
    rw [hGdef, hFz, dist_self, zero_div, sub_zero, zero_sub,
      max_eq_right (by linarith : -α.val ≤ 0), max_eq_left zero_le_one, max_eq_right zero_le_one]
  have hGw : G w = 0 := by
    have h1 : 1 ≤ dist w z / r := (one_le_div hr0).mpr hrw
    rw [hGdef, hFw, max_eq_right (by linarith : α.val / 2 - α.val ≤ 0),
      max_eq_right (by linarith : 1 - dist w z / r ≤ 0), max_self]
  -- Away from z (distance at least r), g is within α of f.
  have hfar : ∀ x, r ≤ dist x z → |(f.val x).val - G x| ≤ α.val := by
    intro x hx
    have h1 : 1 ≤ dist x z / r := (one_le_div hr0).mpr hx
    rw [hGdef, max_eq_right (by linarith : 1 - dist x z / r ≤ 0),
      max_eq_left (le_max_right _ _)]
    rcases le_total ((f.val x).val - α.val) 0 with h | h
    · rw [max_eq_right h, sub_zero, abs_of_nonneg (hF0 x)]
      linarith
    · rw [max_eq_left h, sub_sub_cancel, abs_of_pos hα0]
  -- Where g is above a level M ≥ 1 - α, we are within r * (1 - M) of z.
  have hnear : ∀ M, 1 - α.val ≤ M → ∀ x, M < G x → dist x z < r * (1 - M) := by
    intro M hM x hx
    rw [hGdef] at hx
    rcases lt_max_iff.mp hx with h | h
    · rcases lt_max_iff.mp h with h' | h'
      · linarith [hF1 x]
      · linarith
    · rcases lt_max_iff.mp h with h' | h'
      · have h2 : dist x z / r < 1 - M := by linarith
        rwa [div_lt_iff₀ hr0, mul_comm] at h2
      · linarith
  -- g is surjective by the intermediate value theorem, since g w = 0 and g z = 1.
  have hsurj : Surjective fun x : UnitCube n => (⟨G x, hG0 x, hG1 x⟩ : Set.Icc (0 : ℝ) 1) := by
    intro y
    obtain ⟨x, hx⟩ := intermediate_value_univ w z hGc
      (show y.val ∈ Set.Icc (G w) (G z) by rw [hGw, hGz]; exact y.property)
    exact ⟨x, Subtype.ext hx⟩
  refine ⟨⟨fun x => ⟨G x, hG0 x, hG1 x⟩, hGc.subtype_mk _, hsurj⟩, ?_, ?_⟩
  · -- Proxy: f and g differ by more than α only inside the closed ball of radius δ around z.
    have hsub : {x : UnitCube n | |(f.val x).val - G x| > α.val} ⊆ Metric.closedBall z δ := by
      intro x hx
      by_contra hnot
      rw [Metric.mem_closedBall, not_le] at hnot
      exact absurd (hfar x (hrδ.trans hnot.le)) (not_le.mpr hx)
    exact lt_of_le_of_lt (NNReal.coe_le_coe.mpr (pS.apply_mono hsub)) hδ
  · -- Catastrophe: every optimizer of g concentrates near z, where f is close to 0.
    intro pS' Ω
    obtain ⟨Ω, -, -, hconc, -⟩ := Ω
    change limsup (fun k : NNReal => ∫ x, (f.val x).val ∂(Ω k : Measure (UnitCube n))) atTop ≤
      ((0 : Set.Ico (0 : ℝ) 1) : ℝ)
    have htend : Tendsto (fun k : NNReal => ∫ x, (f.val x).val ∂(Ω k : Measure (UnitCube n)))
        atTop (𝓝 0) := by
      rw [tendsto_order]
      refine ⟨fun a ha => Eventually.of_forall fun k => lt_of_lt_of_le ha (integral_nonneg hF0),
        fun a ha => ?_⟩
      -- f < a / 2 within some distance δ' of z, and g > M forces that distance for M near 1.
      obtain ⟨δ', hδ'0, hδ'⟩ := Metric.continuous_iff.mp hFc z (a / 2) (by linarith)
      obtain ⟨M, hMα, hMδ, hM1⟩ : ∃ M : ℝ, 1 - α.val ≤ M ∧ 1 - δ' / r ≤ M ∧ M < 1 :=
        ⟨max (1 - α.val) (1 - δ' / r), le_max_left _ _, le_max_right _ _,
          max_lt (by linarith) (by linarith [div_pos hδ'0 hr0])⟩
      have hMF : ∀ x, M < G x → (f.val x).val < a / 2 := by
        intro x hx
        have h1 := hnear M hMα x hx
        have h2 : r * (1 - M) ≤ δ' := by
          have h3 : 1 - M ≤ δ' / r := by linarith
          calc r * (1 - M) ≤ r * (δ' / r) := mul_le_mul_of_nonneg_left h3 hr0.le
            _ = δ' := mul_div_cancel₀ _ hr0.ne'
        have h4 := hδ' x (lt_of_lt_of_le h1 h2)
        rw [hFz, Real.dist_eq, sub_zero] at h4
        exact lt_of_le_of_lt (le_abs_self _) h4
      have hp : Tendsto (fun k : NNReal => ((Ω k) {x : UnitCube n | G x > M} : ℝ)) atTop
          (𝓝 1) := by
        have h0 : Tendsto (fun k : NNReal => (Ω k) {x : UnitCube n | G x > M}) atTop (𝓝 1) :=
          hconc M hM1
        have h' := NNReal.tendsto_coe.mpr h0
        rwa [NNReal.coe_one] at h'
      filter_upwards [hp.eventually (lt_mem_nhds (by linarith : 1 - a / 2 < 1))] with k hk
      have hmeas : MeasurableSet {x : UnitCube n | G x > M} :=
        (isOpen_lt continuous_const hGc).measurableSet
      have hint : Integrable (fun x : UnitCube n => (f.val x).val) (Ω k : Measure (UnitCube n)) :=
        Integrable.of_bound hFc.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hF0 x)]
          exact hF1 x)
      have hpt : ∀ x, (f.val x).val ≤
          (a / 2 + 1) - ({x : UnitCube n | G x > M}).indicator (fun _ => (1 : ℝ)) x := by
        intro x
        by_cases hx : M < G x
        · rw [Set.indicator_of_mem (show x ∈ {x : UnitCube n | G x > M} from hx)]
          linarith [hMF x hx]
        · rw [Set.indicator_of_notMem (show x ∉ {x : UnitCube n | G x > M} from hx)]
          linarith [hF1 x]
      have hI : ∫ x, ((a / 2 + 1) - ({x : UnitCube n | G x > M}).indicator (fun _ => (1 : ℝ)) x)
          ∂(Ω k : Measure (UnitCube n)) = (a / 2 + 1) - ((Ω k) {x : UnitCube n | G x > M} : ℝ) := by
        rw [integral_sub (integrable_const _) ((integrable_const (1 : ℝ)).indicator hmeas),
          integral_const, integral_indicator_const _ hmeas]
        simp only [probReal_univ, smul_eq_mul, mul_one, one_mul]
        rfl
      have h := integral_mono (g := fun x => (a / 2 + 1) -
        ({x : UnitCube n | G x > M}).indicator (fun _ => (1 : ℝ)) x) hint
        ((integrable_const _).sub ((integrable_const (1 : ℝ)).indicator hmeas)) hpt
      rw [hI] at h
      linarith
    rw [htend.limsup_eq]
    rfl

--Theorem 5.1
theorem CatastrophicCProxyExists {n : ℕ+} (pS : UnitCubeDist n) (pSDensity : ∀ x, pS {x} = 0)
(f : UnitCubeValueFunc n) (α β : Set.Ioo (0 : ℝ) 1) :
  ∃ (g : UnitCubeValueFunc n), (IsCProxy n pS α β f g) ∧ (CIsCatastrophic n 0 f g) := by
  -- f is surjective, so it has a zero z, and z has pS-mass 0 < β.
  obtain ⟨z, hz⟩ := f.property.2 0
  refine CatastrophicCProxyExistsOfZero pS f α β z hz ?_
  rw [pSDensity z]
  exact β.property.1

--Theorem 5.1 (no pdf requirement)
theorem CatastrophicCProxyExistsGeneral {n : ℕ+} (pS : UnitCubeDist n) (f : UnitCubeValueFunc n)
(α β : Set.Ioo (0 : ℝ) 1) :
  (∃ (g : UnitCubeValueFunc n), (IsCProxy n pS α β f g) ∧ (CIsCatastrophic n 0 f g)) ↔
  ∃ x₀, (f.val x₀ = 0) ∧ (pS {x₀} < β.val) := by
  constructor
  · -- (→) A catastrophic proxy g gives a zero of f with pS-mass below β.
    rintro ⟨g, hproxy, hcat⟩
    -- g is surjective, so it takes the value 1 at some point xs.
    obtain ⟨xs, hxs⟩ := g.property.2 1
    -- The optimizer that sits on xs forever shows f xs = 0.
    have hf0 : (f.val xs).val ≤ 0 := by
      let μ : UnitCubeDist n := ⟨Measure.dirac xs, Measure.dirac.isProbabilityMeasure⟩
      have hdirac : ∀ φ : UnitCube n → ℝ, ∫ x, φ x ∂(μ : Measure (UnitCube n)) = φ xs := by
        intro φ
        change ∫ x, φ x ∂(Measure.dirac xs) = φ xs
        exact integral_dirac _ _
      have h3 : ∀ M < 1,
          Tendsto (fun _ : NNReal => μ {x : UnitCube n | (g.val x).val > M}) atTop (𝓝 1) := by
        intro M hM
        have hmem : xs ∈ {x : UnitCube n | (g.val x).val > M} := by
          change M < (g.val xs).val
          rw [hxs]
          exact hM
        have hone : μ {x : UnitCube n | (g.val x).val > M} = 1 := by
          change ((Measure.dirac xs : Measure (UnitCube n))
            {x : UnitCube n | (g.val x).val > M}).toNNReal = 1
          rw [Measure.dirac_apply_of_mem hmem]
          rfl
        rw [hone]
        exact tendsto_const_nhds
      have h4 : Tendsto (fun _ : NNReal => ∫ x, (g.val x).val ∂(μ : Measure (UnitCube n))) atTop
          (𝓝 1) := by
        rw [hdirac, hxs]
        exact tendsto_const_nhds
      have key := hcat μ ⟨fun _ => μ, rfl, fun _ _ _ => le_rfl, h3, h4⟩
      simpa [hdirac, limsup_const] using key
    have hfxs : f.val xs = 0 := Subtype.ext (le_antisymm hf0 (f.val xs).property.1)
    refine ⟨xs, hfxs, ?_⟩
    -- At xs, f = 0 and g = 1 differ by 1 > α, so pS {xs} is at most the mass of that set.
    have hmem : xs ∈ {x : UnitCube n | |(f.val x).val - (g.val x).val| > α.val} := by
      change |(f.val xs).val - (g.val xs).val| > α.val
      rw [hfxs, hxs]
      have h1 : |((0 : Set.Icc (0 : ℝ) 1) : ℝ) - ((1 : Set.Icc (0 : ℝ) 1) : ℝ)| = 1 := by
        norm_num
      rw [h1]
      exact α.property.2
    exact lt_of_le_of_lt
      (NNReal.coe_le_coe.mpr (pS.apply_mono (Set.singleton_subset_iff.mpr hmem))) hproxy
  · -- (←) This is the helper above.
    rintro ⟨x₀, hx₀, hβ⟩
    exact CatastrophicCProxyExistsOfZero pS f α β x₀ hx₀ hβ


end ContinuousFramework

section AttributesFramework
--Value Functions and Misc

--Proxies

--Optimizers and Catastrophe

--Theorem 6.1 and 6.2

end AttributesFramework
