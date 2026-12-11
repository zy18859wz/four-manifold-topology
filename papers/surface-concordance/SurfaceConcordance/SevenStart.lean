import SurfaceConcordance.SevenPresented
import SurfaceConcordance.SevenBallCarry
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six
open Geometric Set Topology SmoothInterior Manifold GraphBuild.Stabilize
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A summand and its given attaching ball. Its topology, point and extension
are packaged to let the number and types of the leaves vary in induction. -/
structure Leaf where
  M : Type
  top : TopologicalSpace M
  haus : T2Space M
  conn : PathConnectedSpace M
  p : M
  ball : Disks 4 Unit M
  ext : Extension ball
  seam : Rim ≃ₜ Rim

attribute [instance] Leaf.top Leaf.haus Leaf.conn

variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
    [ChartedSpace (Euc 4) X] [ChartedSpace (Euc 4) W] [ChartedSpace (Euc 4) Y]
    {K : Set Y} {L : Set X} {i : Y → X}

/-- A simultaneous gluing over Y retaining two regions. K is in Y, L in
the already stabilized manifold X. A single free point in the original
open part suffices for all subsequent disk motions. -/
def Retained (K : Set Y) (i : Y → X) (L : Set X) (j : X → W) : Prop :=
  InjOn j L ∧ (∀ x ∈ L, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ j x) ∧
  ∃ (m : ℕ) (R : Fin m → Leaf) (A : Disks 4 (Fin m) Y)
    (F : ClosedSum W A (P:=fun r => (R r).M) (fun r => (R r).ball) (fun r => (R r).seam)),
    Nonempty (Extension A) ∧
    (∀ y ∈ K, ∃ h : y ∈ A.remains, F.base ⟨y,h⟩ = j (i y)) ∧
    ∃ z : A.remains, (∀ n x, A.e n x ≠ z.val) ∧ F.base z ∉ j '' L

theorem retain_first {D : Disks 4 Unit Y} {P : Type} [TopologicalSpace P] [T2Space P]
    [PathConnectedSpace P] {T : Disks 4 Unit P} {ψ : Rim ≃ₜ Rim}
    (G : Step X D T ψ) (eD : Extension D) (eT : Extension T)
    (l : ExteriorMap D G.base i) (off : K ⊆ (range (D.e ()))ᶜ)
    (gap : ∃ z, z ∉ range (D.e ()) ∧ i z ∉ L) :
    Retained K i L id := by
  let C : New (empty Y) := ⟨D.e (),D.inj (),fun n => Fin.elim0 n⟩
  let F := initial Y (P:=fun _ => P) (fun _ => T) (fun _ => ψ)
  have h : Aligned (P:=fun _ : Fin 1 => P) (B:=fun _ => T) (φ:=fun _ => ψ)
      F (Homeomorph.refl Y) D C := fun _ => rfl
  let E : Extension C.more :=
    { chart := fun _ => eD.chart ()
      emb := fun _ => eD.emb ()
      disj := fun u v ne => (ne (by omega)).elim
      agrees := by
        intro u x
        rw [show u = 0 by omega]
        exact eD.agrees () x }
  obtain ⟨p⟩ := (inferInstance : Nonempty P)
  let R : Fin 1 → Leaf := fun _ => ⟨P, inferInstance, inferInstance, inferInstance,p,T,eT,ψ⟩
  have holds (z) (hz : z ∉ range (D.e ())) : z ∈ C.more.remains :=
    C.mem.mpr ⟨empty_all _,fun y _ eq => hz ⟨y,eq⟩⟩
  refine ⟨injOn_id _, fun x _ => (Diffeomorph.refl (𝓡 4) X ∞).isLocalDiffeomorph x,1,R,C.more,
    h.join G,⟨E⟩,fun y hy => ⟨holds y (off hy),(l y (off hy)).1.symm⟩,?_⟩
  obtain ⟨z,hz,out⟩ := gap
  refine ⟨⟨z,holds z hz⟩,?_,?_⟩
  · intro r x
    rw [show r = 0 by omega]
    exact fun eq => hz ⟨x,eq⟩
  · rintro ⟨u,hu,eq⟩
    have same : u = i z := eq.trans (l _ hz).1.symm
    exact out (same ▸ hu)

end SurfaceConcordance.Sum.Glue.Six
