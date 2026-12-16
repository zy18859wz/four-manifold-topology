module

public import Brunnian.CoveringLink.Replacement

/-! # Matching the closed replacement pieces of the two lifted surgeries -/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set KnotUnits CoverGroups

namespace LiftComparison

variable {M : Four} {K : Tubed M} {d : ℕ} [NeZero d] {m : ℕ}
    {w : FreeGroup (Fin m)} {U D : LinkData (Fin m)} {g : V → V} {S : Satellite K w U D}
    {b : FreeGroup (Fin m) ≃* U.X.π} {c : FreeGroup (Fin m) ≃* D.X.π} {i : Fin m}
    {C : BranchedLink U b i d} {B : BranchedLink D c i d} (F : LiftComparison C B g)
    {l r : ZMod d → V → V}

/-- Identify each inserted copy of the companion by the actual lifted comparison,
including the prescribed seam map. The sheet numberings can differ. -/
theorem pieces (P : AxisInputs) (h : S.Matches g)
    (hl : Branched.Lifts d C.q handle C.F.X.pts S.t l)
    (hr : Branched.Lifts d B.q K.ext.pts B.F.X.pts id r) :
    ∃ τ : Equiv.Perm (ZMod d), ∀ j,
      TopIso F.G (l j '' handle) (r (τ j) '' K.ext.pts) ∧
      EqOn (F.G ∘ l j) (r (τ j) ∘ g ∘ S.t) handle ∧
      EqOn (F.G ∘ l j) (r (τ j) ∘ S.f ∘ S.t) seam := by
  obtain ⟨T,hT⟩ := P.std.model
  have conn : IsConnected handle := hT ▸ T.isConnected
  obtain ⟨z,hz⟩ := conn.nonempty
  have ht : TopIso (g ∘ S.t) handle K.ext.pts :=
    (h.top.restrict S.solid.maps.image_subset h.companion).comp S.solid.onto_image.top
  have u (j) : MapsTo (l j) handle (sphere 4) :=
    (hl.emb j).maps.mono_right C.F.exterior_sub
  have hB : SmoothCoverOn d B.q B.F.X.pts D.X.pts := by
    rw [← B.pMap]
    exact .of_cover B.p B.degree
  have get (j) : ∃ k, EqOn (F.G ∘ l j) (r k ∘ g ∘ S.t) handle := by
    have e : EqOn (B.q ∘ F.G ∘ l j) (g ∘ S.t) handle :=
      fun _ hx => (F.project (u j hx)).trans (congrArg g (hl.project j hx))
    have m : MapsTo (F.G ∘ l j) handle B.F.X.pts := by
      intro x hx
      apply (B.preimage _ (F.top.maps (u j hx))).mp
      rw [show B.q (F.G (l j x)) = (g ∘ S.t) x from e hx]
      exact (h.exterior P.shapes.capFace).maps (inside_subset (S.tube.maps hx))
    obtain ⟨k,y,hy,ey⟩ := (hr.full _ (m hz)).mp ⟨_,ht.maps hz,(e hz).symm⟩
    have hy' : y = (g ∘ S.t) z := (hr.project k hy).symm.trans
      ((congrArg B.q ey).trans (e hz))
    subst y
    refine ⟨k,hB.unique conn.isPreconnected m ((hr.emb k).maps.comp ht.maps)
      (F.top.continuous.comp (hl.emb j).smooth.continuousOn (u j))
      ((hr.emb k).smooth.continuousOn.comp ht.continuous ht.maps)
      (fun x hx => (e hx).trans (hr.project k (ht.maps hx)).symm) hz ey.symm⟩
  choose f hf using get
  have inj : Injective f := by
    intro j k e
    by_contra ne
    have eq := F.top.inj (u j hz) (u k hz)
      ((hf j hz).trans ((congrArg (fun t => r t ((g ∘ S.t) z)) e).trans (hf k hz).symm))
    exact disjoint_left.mp (hl.disjoint ne) ⟨z,hz,eq⟩ ⟨z,hz,rfl⟩
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),fun j =>
    ⟨F.top.restrict (u j).image_subset ?_,hf j,?_⟩⟩
  · rw [← image_comp,image_congr (hf j),image_comp,ht.image]
    rfl
  · intro x hx
    exact (hf j (Basis.seam_handle hx)).trans
      (congrArg (r (f j)) (h.outside ((S.overlap P).ge ⟨x,hx,rfl⟩).2))

end LiftComparison
end Brunnian
