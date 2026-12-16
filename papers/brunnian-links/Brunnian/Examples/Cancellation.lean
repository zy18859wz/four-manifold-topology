module

public import Brunnian.Surgery.InStages
public import Brunnian.Basis.StandardLink
public import Brunnian.Examples.Nonprimitive

/-!
# A simultaneous surgery with nonprimitive attaching circles

After surgery on the extra generator x, each of the surviving words
y[y,x] represents the corresponding free generator in the quotient.
Thus the remaining surgeries cancel all remaining product summands.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Nonprimitive
open Set Function Brunnian.Basis Stages CoverGroups Subgroup

variable {ι : Type} {X Y : Four} {a b p : V → V} {u : ι → V → V}

theorem quotient_words (P : SurgeryInputs) (B : FreeGroup (Option ι) ≃* X.π)
    (ha : Represents X a (B (FreeGroup.of none)))
    (hu : ∀ i, Represents X (u i) (B (word i))) (t : Tubes handle X.pts (add a u))
    (f : Surgery X.pts Y.pts a b p) :
    ∃ C : FreeGroup ι ≃* Y.π, ∀ i, Represents Y (p ∘ u i) (C (FreeGroup.of i)) := by
  obtain ⟨D,i,j,q,hD,hi,hj,hπ,hq,hker,hcomp⟩ :=
    surgery_quotient P f (fun _ => B (FreeGroup.of none)) (fun _ => ha)
  rw [Set.range_const] at hker
  have hq0 : q (B (FreeGroup.of none)) = 1 := by
    rw [← MonoidHom.mem_ker,hker]
    exact subset_normalClosure (mem_singleton _)
  let C := (survivingBasis B {none} q.ker (by rw [hker]; simp [killedBasis])).trans
    (QuotientGroup.quotientKerEquivOfSurjective q hq)
  refine ⟨(FreeGroup.freeGroupCongr (someEquiv ι)).trans C,fun k => ?_⟩
  have hd : MapsTo (u k) (sphere 1) D.pts := by
    rw [hD,drill_single]
    intro x hx
    refine ⟨t.maps (some k) (core_subset hx),fun he => ?_⟩
    exact disjoint_left.mp (t.disjoint (show some k ≠ none from by simp)) ⟨x,core_subset hx,rfl⟩
      (image_mono inside_subset he)
  have hr := (through_puncture i hi hπ (hu k) hd).map j
  rw [hj,hcomp] at hr
  change Represents Y (p ∘ u k) (q (i.equiv hπ ((i.equiv hπ).symm (B (word k))))) at hr
  rw [MulEquiv.apply_symm_apply] at hr
  have key : q (B (word k)) = q (B (FreeGroup.of (some k))) :=
    kill_x (q.comp B.toMonoidHom) hq0 k
  rw [key] at hr
  have keep : (FreeGroup.freeGroupCongr (someEquiv ι)) (FreeGroup.of k) =
      FreeGroup.of (someEquiv ι k) := by simp
  simp only [C,MulEquiv.trans_apply,keep,survivingBasis_of]
  exact hr

/-- The first move, considered as surgery on the singleton subfamily
of the *auxiliary* genuine basis. -/
theorem as_first {w : ι → V → V} (f : Surgery X.pts Y.pts a b p) :
    CircleSurgery X.pts Y.pts
      (fun j : ({none} : Set (Option ι)) => add a w j.val) (fun _ => b) p := by
  have he : (fun j : ({none} : Set (Option ι)) => add a w j.val) = fun _ => a := by
    funext j
    rw [show j.val = none from j.property]
    rfl
  rw [he]
  refine ⟨⟨fun _ => f.emb,fun _ _ ne => False.elim (ne (Subsingleton.elim _ _))⟩,
    ⟨fun _ => f.beltTube,fun _ _ ne => False.elim (ne (Subsingleton.elim _ _))⟩,
    ?_,fun _ => f.seamEq ()⟩
  simpa only [drill,iUnion_const] using f.outside

theorem cancel [Finite ι] (H : BasisInputs) {n : ℕ} (hX : IsJ n X)
    (B : FreeGroup (Option ι) ≃* X.π)
    {w : ι → V → V} (t : Tubes handle X.pts (add a w))
    (r : ∀ j, Represents X (add a w j) (B (FreeGroup.of j)))
    (s : Tubes handle X.pts (add a u)) (h : ∀ i, Represents X (u i) (B (word i))) :
    ∃ v q, CircleSurgery X.pts (sphere 4) (add a u) v q := by
  have ta : Tubes handle X.pts (fun _ : Unit => a) :=
    ⟨fun _ => t.emb none,fun _ _ ne => False.elim (ne (Subsingleton.elim _ _))⟩
  obtain ⟨Y,v,p,f⟩ := H.surgery.construct X ta
  have hf : Surgery X.pts Y.pts a (v ()) p := f
  have cy := H.closed f hX.1
  obtain ⟨S⟩ := H.gluing.round
  have j : WithHandles n S.S.pts X.pts := S.pts.symm ▸ hX.2
  have result := (partial_surgery H.position H.gluing S.closed S.sc hX.1 cy j t B r
    (as_first hf)).1
  obtain ⟨C,hC⟩ := quotient_words H.surgery B (r none) h s hf
  obtain ⟨Z,d,q,g⟩ := H.surgery.construct Y (remaining hf cy s)
  have cz := H.closed g cy
  obtain ⟨hd,_⟩ := basis_surgery_all H S.closed S.sc cy result C hC g
  rw [S.pts] at hd
  obtain ⟨e,he⟩ := hd.symm
  exact ⟨_,_,(combine H.gluing.shapes cz s hf g).post he⟩

end Brunnian.Nonprimitive
