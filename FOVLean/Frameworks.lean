module

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Logic.Function.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Tactic.FinCases
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

open Filter Topology Function MeasureTheory

section FiniteFramework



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
theorem CatastrophicCProxyExists {n : ℕ+} (f : UnitCubeValueFunc n)
(α β : Set.Ioo (0 : ℝ) 1) :
  ∃ (g : UnitCubeValueFunc n), IsCatastrophic n 0 f g := by
  sorry


end ContinuousFramework

section AttributesFramework

end AttributesFramework
