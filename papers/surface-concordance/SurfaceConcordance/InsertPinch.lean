import SurfaceConcordance.InsertMu

/-! A genuine collapse of a separating sphere. The open inner ball has
a smooth coordinate in the punctured 3-sphere. -/
noncomputable section
namespace SurfaceConcordance.Sphere
open Geometric Topology Filter Set
open scoped Manifold ContDiff Classical
variable (S : Type*) [TopologicalSpace S] [ChartedSpace (Euc 2) S]
    {T : Type} [TopologicalSpace T] [ChartedSpace (Euc 3) T] (c : Chart T)

structure Pinch where
  x : S × I
  ht : 0 < x.2 ∧ x.2 < 1
  d : C(S × I,S × I)
  sph : C(S × I,T)
  j : OpenPartialHomeomorph (S × I) T
  same : ∀ z ∈ j.source, sph z = j z
  pole : ∀ z ∉ j.source, sph z = c.pole
  target : j.target = {c.pole}ᶜ
  sm : ContMDiffOn (cyl 2) (𝓡 3) ∞ j j.source
  si : ContMDiffOn (𝓡 3) (cyl 2) ∞ j.symm j.target
  collapse : ∀ z, d z = x ↔ z ∈ closure j.source
  outside : Set.InjOn d (closure j.source)ᶜ
  bottom : ∀ᶠ t in 𝓝 (0:I), ∀ z, d (z,t) = (z,t)
  top : ∀ᶠ t in 𝓝 (1:I), ∀ z, d (z,t) = (z,t)
  interior : ∀ u, 0 < u.2 → u.2 < 1 → 0 < (d u).2 ∧ (d u).2 < 1

variable {S c} {Y : Type*} [TopologicalSpace Y]

def Pinch.glue (P : Pinch S c) (a : C(S × I,Y)) (b : C(T,Y)) (hb : b c.pole = a P.x) :
    C(S × I,Y) where
  toFun z := if z ∈ P.j.source then b (P.sph z) else a (P.d z)
  continuous_toFun := by
    apply Continuous.if _ (b.continuous.comp P.sph.continuous) (a.continuous.comp P.d.continuous)
    intro z hz
    change z ∈ frontier P.j.source at hz
    rw [frontier,P.j.open_source.interior_eq] at hz
    dsimp
    rw [P.pole _ hz.2,(P.collapse _).mpr hz.1,hb]

def atPole (c : Chart T) {x : Y} (b : C(T,Y)) (hb : b c.pole = x) : PiThree Y x :=
  Additive.ofMul ⟦(⟨b.comp c.param,fun z hz =>
    (congrArg b ((c.boundary z).mpr hz)).trans hb⟩ : GenLoop (Fin 3) Y x)⟧

end SurfaceConcordance.Sphere
