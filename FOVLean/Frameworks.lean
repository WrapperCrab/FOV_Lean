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

--Theorem 5.1
theorem CatastrophicCProxyExists {n : ℕ+} (pS : UnitCubeDist n) (f : UnitCubeValueFunc n)
(α β : Set.Ioo (0 : ℝ) 1) :
  ∃ (g : UnitCubeValueFunc n), (IsCProxy n pS α β f g) ∧ (CIsCatastrophic n 0 f g) := by
  sorry

--The statement of CatastrophicCProxyExists is false as written. This is its negation.
--Counterexample: n = 1, f the coordinate function, pS the point mass at the origin z, and
--α = β = 1/2. If g is catastrophic, then f = 0 at every point where g = 1 (run the optimizer
--that sits on that point forever). The only zero of f is z, so g z = 1 while f z = 0. Then z
--lies in the set where f and g differ by more than α, and pS gives that set mass 1 > β.
theorem NotCatastrophicCProxyExists :
    ¬ (∀ {n : ℕ+} (pS : UnitCubeDist n) (f : UnitCubeValueFunc n) (α β : Set.Ioo (0 : ℝ) 1),
      ∃ (g : UnitCubeValueFunc n), (IsCProxy n pS α β f g) ∧ (CIsCatastrophic n 0 f g)) := by
  intro h
  let z : UnitCube 1 := fun _ => 0
  let pS : UnitCubeDist 1 := ⟨Measure.dirac z, Measure.dirac.isProbabilityMeasure⟩
  let f : UnitCubeValueFunc 1 :=
    ⟨fun x => x 0, continuous_apply 0, fun y => ⟨fun _ => y, rfl⟩⟩
  obtain ⟨g, hproxy, hcat⟩ := h pS f ⟨1 / 2, by norm_num⟩ ⟨1 / 2, by norm_num⟩
  -- g is surjective, so it takes the value 1 at some point xs.
  obtain ⟨xs, hxs⟩ := g.property.2 1
  -- The optimizer that sits on xs forever shows f xs = 0.
  have hf0 : ((f.val xs : Set.Icc (0 : ℝ) 1) : ℝ) ≤ 0 := by
    let μ : UnitCubeDist 1 := ⟨Measure.dirac xs, Measure.dirac.isProbabilityMeasure⟩
    have hdirac : ∀ φ : UnitCube 1 → ℝ, ∫ x, φ x ∂(μ : Measure (UnitCube 1)) = φ xs := by
      intro φ
      change ∫ x, φ x ∂(Measure.dirac xs) = φ xs
      exact integral_dirac _ _
    have h3 : ∀ M < 1,
        Tendsto (fun _ : NNReal => μ {x : UnitCube 1 | (g.val x).val > M}) atTop (𝓝 1) := by
      intro M hM
      have hmem : xs ∈ {x : UnitCube 1 | (g.val x).val > M} := by
        change M < (g.val xs).val
        rw [hxs]
        exact hM
      have hone : μ {x : UnitCube 1 | (g.val x).val > M} = 1 := by
        change ((Measure.dirac xs : Measure (UnitCube 1))
          {x : UnitCube 1 | (g.val x).val > M}).toNNReal = 1
        rw [Measure.dirac_apply_of_mem hmem]
        rfl
      rw [hone]
      exact tendsto_const_nhds
    have h4 : Tendsto (fun _ : NNReal => ∫ x, (g.val x).val ∂(μ : Measure (UnitCube 1))) atTop
        (𝓝 1) := by
      rw [hdirac, hxs]
      exact tendsto_const_nhds
    have key := hcat μ ⟨fun _ => μ, rfl, fun _ _ _ => le_rfl, h3, h4⟩
    simpa [hdirac, limsup_const] using key
  -- The only zero of f is z, so xs = z.
  have hxz : xs = z := by
    funext i
    have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    rw [hi]
    exact le_antisymm hf0 (xs 0).property.1
  subst hxz
  -- So z is a point where f and g differ by more than α = 1/2 ...
  have hmem : z ∈ {x : UnitCube 1 | |(f.val x).val - (g.val x).val| > (1 / 2 : ℝ)} := by
    change |((0 : Set.Icc (0 : ℝ) 1) : ℝ) - (g.val z).val| > 1 / 2
    rw [hxs]
    norm_num
  -- ... and pS gives that set mass 1, which is not below β = 1/2.
  have hone : pS {x : UnitCube 1 | |(f.val x).val - (g.val x).val| > (1 / 2 : ℝ)} = 1 := by
    change ((Measure.dirac z : Measure (UnitCube 1))
      {x : UnitCube 1 | |(f.val x).val - (g.val x).val| > (1 / 2 : ℝ)}).toNNReal = 1
    rw [Measure.dirac_apply_of_mem hmem]
    rfl
  have hlt : ((pS {x : UnitCube 1 | |(f.val x).val - (g.val x).val| > (1 / 2 : ℝ)} : NNReal) : ℝ)
      < 1 / 2 := hproxy
  rw [hone] at hlt
  norm_num at hlt

end ContinuousFramework

section AttributesFramework
--Value Functions and Misc

--Proxies

--Optimizers and Catastrophe

--Theorem 6.1 and 6.2

end AttributesFramework
