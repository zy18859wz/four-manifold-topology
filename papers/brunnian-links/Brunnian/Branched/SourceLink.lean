module

public import Brunnian.Branched.Source
public import Brunnian.Branched.Complete

/-!
# Covering links from a prescribed map on an arbitrary closed source

The identification with the standard sphere takes the entire preimage
of each nonbranch component to precisely the union of its d lifts.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set KnotUnits CoverGroups

variable {ι : Type} [DecidableEq ι] {D : LinkData ι} {b : FreeGroup ι ≃* D.X.π}
    {i : ι} {d : ℕ} [NeZero d]

theorem BranchedLink.sphere_preimage (B : BranchedLink D b i d)
    (k : {k // k ≠ i}) {x : V} (hx : x ∈ sphere 4) :
    B.q x ∈ D.L k.val ↔ ∃ j, x ∈ B.Λ.L (j,k) := by
  constructor
  · rintro ⟨z,hz,he⟩
    obtain ⟨j,w,hw,rfl⟩ := (B.tubes.full k x hx).mp ⟨z,hz.1,he⟩
    have eq := (D.tubes.emb k.val).inj hz.1 hw
      (he.trans (B.tubes.formula (j,k) w hw))
    exact ⟨j,w,eq ▸ hz,rfl⟩
  · rintro ⟨j,z,hz,rfl⟩
    exact ⟨z,hz,(B.tubes.formula (j,k) z hz.1).symm⟩

theorem branched_of_source [Finite ι] {M : Four} {v q : V → V}
    (H : Branched.Inputs) (b : FreeGroup ι ≃* D.X.π) (hb : MeridianBasis D.X D.u b)
    (hE : Diffeomorphic (sphere 4 \ D.u i '' int4 cap) handle)
    (a : BranchedSource M (D.u i) v q d) :
    ∃ (f : V → V) (B : BranchedLink D b i d), IsDiff f M.pts (sphere 4) ∧
      EqOn (B.q ∘ f) q M.pts ∧ B.F.u none = f ∘ v ∧
      ∀ k : {k // k ≠ i}, f '' (M.pts ∩ q ⁻¹' D.L k.val) = ⋃ j, B.Λ.L (j,k) := by
  obtain ⟨f,g,hf,_,hgf,_,h⟩ := a.normalize H hE
  obtain ⟨B,hB,hB'⟩ := branched_of_map H b hb hE h
  have he : EqOn (B.q ∘ f) q M.pts := by
    rw [hB]
    exact fun _ hx => congrArg q (hgf hx)
  refine ⟨f,B,hf,he,hB',fun k => ?_⟩
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨z,⟨hz,hz'⟩,rfl⟩
    apply (B.sphere_preimage k (hf.maps hz)).mp
    rw [show B.q (f z) = q z from he hz]
    exact hz'
  · rintro ⟨j,hj⟩
    have hx := B.Λ.subset _ hj
    obtain ⟨z,hz,rfl⟩ := hf.onto hx
    refine ⟨z,⟨hz,?_⟩,rfl⟩
    rw [mem_preimage,← he hz]
    exact (B.sphere_preimage k hx).mpr ⟨j,hj⟩

end Brunnian
