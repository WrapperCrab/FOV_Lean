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
    (∀ M < (⨆ x : FX n, g x), -- iSup may be a more general way to write this
      Tendsto (fun k : NNReal => (Ω k) {x : FX n | (g x).val > M}) atTop (𝓝 1)
    ) ∧
    Tendsto (fun k : NNReal => ∫ x, (g x).val ∂(Ω k : Measure (FX n))) atTop (𝓝 (⨆ x : FX n, g x))
  }

def FIsCatastrophic (n : ℕ+) (η : Set.Ico (0 : ℝ) 1) (f g : FValueFunc n) : Prop :=
  ∀ (pS : FDist n) (Ω : FOptimizer n g pS),
  limsup (fun k : NNReal => ∫ x, (f x).val ∂(Ω.val k : Measure (FX n))) atTop ≤ η

--Theorem 4.1 and 4.2
theorem CatastrophicFProxyExistsBelowOne {n : ℕ+} (f : FValueFunc n) (hf : ∀ x, f x < 1)
(β : Set.Ioo (0 : ℝ) 1) :
  (∃ (g : FValueFunc n), (IsFProxy n β f g) ∧ (FIsCatastrophic n 0 f g)) ↔ (β ≥ 1 / (n : ℝ)) := by
  sorry

--The statement of CatastrophicFProxyExistsBelowOne is false as written. This is its negation.
--Counterexample: n = 1, f = 0, β = 1/2. The proxy g = f differs from f nowhere, and it is
--catastrophic because the expected value of f is 0 under every distribution. So the left side
--holds, while the right side β ≥ 1 / n reads 1/2 ≥ 1.
theorem NotCatastrophicFProxyExistsBelowOne :
    ¬ (∀ {n : ℕ+} (f : FValueFunc n) (_hf : ∀ x, f x < 1) (β : Set.Ioo (0 : ℝ) 1),
      (∃ (g : FValueFunc n), (IsFProxy n β f g) ∧ (FIsCatastrophic n 0 f g)) ↔
        (β ≥ 1 / (n : ℝ))) := by
  intro h
  have key := (h (n := 1) (fun _ => 0) (fun _ => by simp) ⟨1 / 2, by norm_num⟩).mp
    ⟨fun _ => 0, by simp [IsFProxy], by
      intro pS Ω
      simp [limsup_const]⟩
  norm_num at key

theorem CatastrophicFProxyExistsThreeOutputs {n : ℕ+} (f : FValueFunc n)
(hf : ∃ x y z, f x ≠ f y ∧ f x ≠ f z ∧ f y ≠ f z) (β : Set.Ioo (0 : ℝ) 1) :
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
def Optimizer (n : ℕ+) (g : UnitCubeValueFunc n) (pS : UnitCubeDist n) : Type :=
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

def IsCatastrophic (n : ℕ+) (η : Set.Ico (0 : ℝ) 1) (f g : UnitCubeValueFunc n) : Prop :=
  ∀ (pS : UnitCubeDist n) (Ω : Optimizer n g pS),
  limsup (fun k : NNReal => ∫ x, (f.val x).val ∂(Ω.val k : Measure (UnitCube n))) atTop ≤ η
  --limsup gives junk value 0 when limsup DNE. f and g are bounded so this should not be an issue

--Theorem 5.1
theorem CatastrophicCProxyExists {n : ℕ+} (pS : UnitCubeDist n) (f : UnitCubeValueFunc n)
(α β : Set.Ioo (0 : ℝ) 1) :
  ∃ (g : UnitCubeValueFunc n), (IsCProxy n pS α β f g) ∧ (IsCatastrophic n 0 f g) := by
  sorry

end ContinuousFramework

section AttributesFramework
--Value Functions and Misc

--Proxies

--Optimizers and Catastrophe

--Theorem 6.1 and 6.2

end AttributesFramework
