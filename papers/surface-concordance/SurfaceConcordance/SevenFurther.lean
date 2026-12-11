import SurfaceConcordance.SevenStep
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six
open Geometric Set Topology SmoothInterior Manifold GraphBuild.Stabilize
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
    [ChartedSpace (Euc 4) X] [ChartedSpace (Euc 4) W] [ChartedSpace (Euc 4) Y]
    {K : Set Y} {L : Set X} {i : Y → X}
variable [CompactSpace Y] [T2Space Y]
    {ι : Type*} [Finite ι] {S : ι → Type*} [∀ r,TopologicalSpace (S r)]
    [∀ r,ChartedSpace (Euc 2) (S r)] [∀ r,IsManifold (𝓡 2) ∞ (S r)]
    [∀ r,T2Space (S r)] [∀ r,SecondCountableTopology (S r)] [∀ r,CompactSpace (S r)]
variable {k : ℕ} {R : Fin k → Type} [∀ r,TopologicalSpace (R r)]
    {T : ∀ r,Disks 4 Unit (R r)} {ψ : Fin k → Rim ≃ₜ Rim}
    {a : ∀ r,S r → X} {g : ∀ r,S r → W}

theorem SmoothSequence.retain_stabilized (seq : SmoothSequence a k R T ψ W g)
    (p : ∀ r,R r) (haus : ∀ r,T2Space (R r)) (path : ∀ r,PathConnectedSpace (R r))
    (ext : ∀ r,Extension (T r))
    (st : Retained K i L id) (comp : IsCompact L) (ne : L.Nonempty)
    (sub : i '' K ⊆ L) :
    ∃ j : X → W, Retained K i L j ∧ ∀ r y, j (a r y) = g r y := by
  induction seq with
  | refl => exact ⟨id,st,fun _ _ => rfl⟩
  | @attach k P tp B φ W V tw tv cw cv mw hw sw conn o s es prev b pos ds D disk G q agrees loc g next ih =>
    obtain ⟨j,ret,fixed⟩ := ih (fun n => p n.succ) (fun n => haus n.succ) (fun n => path n.succ) (fun n => ext n.succ)
    let Q : Leaf := ⟨P 0, inferInstance, haus 0, path 0,
      p 0,B 0,ext 0,φ 0⟩
    obtain ⟨m,ok,fix⟩ := ret.step comp ne sub o s es b pos ds disk Q G q agrees loc
    refine ⟨_,ok,?_⟩
    intro r y
    obtain ⟨h,nx⟩ := next r y
    change q (m (j (a r y))) = _
    rw [fixed,fix]
    exact (agrees ⟨_,h⟩).trans nx

end SurfaceConcordance.Sum.Glue.Six
