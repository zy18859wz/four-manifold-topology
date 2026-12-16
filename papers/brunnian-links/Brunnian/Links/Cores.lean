module

public import Brunnian.Links.Tubes
public import Brunnian.Basis.Summands

/-!
# From boundaries to cores

We retract S¹ × D³ to its core by linear contraction of the fiber, and
compare the resulting map on π₁ with the one from the boundary. All the
comparisons keep the arbitrary basings, so an entire free basis, and not
just its image in first homology, goes through the filling.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set ContinuousMap KnotUnits

variable {C : Body 1} {H X Y : Four} {u v : V → V} {x : X.π}

theorem coreIso (hC : C.pts = sphere 1) (hH : H.pts = handle)
    (i : Emb C H) (hi : i.f = id) : Bijective i.π := by
  have pr (x : H.pts) : fiberBall 0 0 x.val ∈ C.pts := by
    have hx := hH.le x.property
    rw [hC]
    refine ⟨fun j hj => ?_,?_⟩
    · simp [fiberBall,show ¬ j.val < 2 by omega]
    · have e := hx.2.1
      rw [squareSum02] at e
      simpa [squareSum02,fiberBall] using e
  let r : C(H.pts,C.pts) := ⟨fun x => ⟨_,pr x⟩,
    ((fiberBall_smooth 0 0).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have a : r.comp i.emb.map = ContinuousMap.id _ := by
    ext x j
    change fiberBall 0 0 (i.f x.val) j = x.val j
    rw [hi,id_eq]
    by_cases h : j.val < 2
    · simp [fiberBall,h]
    · simp [fiberBall,h,(hC.le x.property).1 j (by omega)]
  have maps (t : unitInterval) (x : H.pts) : fiberBall 0 t.val x.val ∈ H.pts :=
    hH.ge (fiberBall_maps t.property.1 (by simpa using t.property.2) (hH.le x.property))
  have b : (i.emb.map.comp r).Homotopic (ContinuousMap.id _) := by
    refine ⟨⟨⟨fun z => ⟨_,maps z.1 z.2⟩,?_⟩,?_,?_⟩⟩
    · apply Continuous.subtype_mk
      apply continuous_pi
      intro j
      have hc : Continuous (fun z : unitInterval × H.pts => z.2.val j) :=
        (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
      by_cases h : j.val < 2
      · simpa [fiberBall,h] using hc
      · simp only [fiberBall,h,↓reduceIte,ite_self,zero_add]
        exact (continuous_subtype_val.comp continuous_fst).mul hc
    · intro x
      apply Subtype.ext
      exact (congrFun hi (fiberBall 0 0 x.val)).symm
    · intro x
      apply Subtype.ext
      exact congrFun fiberBall_zero_one x.val
  exact Partner.iso_of_equivalence i ⟨i.emb.map,r,by rw [a],b⟩ (fun _ => rfl)

/-- A chosen orientation of a generator of the entire solid tube. -/
def TubeWord (X : Four) (u : V → V) (x : X.π) : Prop :=
  ∃ (H : Four) (i : Emb H X) (e : Zed ≃* H.π), H.pts = handle ∧
    i.f = u ∧ i.π (e zGen) = x

theorem TubeWord.represents (h : TubeWord X u x) (hc : ∃ C : Body 1, C.pts = sphere 1) :
    Represents X u x := by
  obtain ⟨H,i,e,hH,rfl,rfl⟩ := h
  obtain ⟨A,hA⟩ := hc
  let j := Emb.incl A H (by rw [hA,hH]; exact Basis.core_subset)
  let a := j.equiv (coreIso hA hH j rfl)
  exact ⟨A,i.comp j,e.trans a.symm,hA,rfl,congrArg i.π (a.apply_symm_apply (e zGen))⟩

theorem TubeWord.meridian (h : TubeWord X u x) (std : HandleFacts) : Meridian X u x := by
  obtain ⟨H,i,e,hH,rfl,rfl⟩ := h
  obtain ⟨D,j,hD,_,hj,hb⟩ := std.seamIso hH
  rw [hH,std.boundary] at hD
  exact ⟨D,i.comp j,e.trans (j.equiv hb).symm,hD,
    fun z _ => congrArg i.f (congrFun hj z),congrArg i.π ((j.equiv hb).apply_symm_apply (e zGen))⟩

theorem tubeWord_of_factor {n : ℕ} {A : Body n} (hH : H.pts = handle)
    (i : Emb H X) (j : Emb A H) (a : Emb A X) (e : Zed ≃* A.π) (hb : Bijective j.π)
    (he : EqOn (i.f ∘ j.f) a.f A.pts) :
    TubeWord X i.f (a.π (e zGen)) := by
  obtain ⟨g,hg⟩ := ((i.comp j).induced.congr he).conjugate a.induced
  exact ⟨H,⟨i.f,_,i.emb,i.induced.conj g⟩,e.trans (j.equiv hb),hH,rfl,(hg (e zGen)).symm⟩

theorem Represents.tubeWord (h : Represents X u x) (std : HandleFacts)
    (hu : IsEmb u handle X.pts) : TubeWord X u x := by
  obtain ⟨A,a,e,hA,rfl,rfl⟩ := h
  obtain ⟨B,hB⟩ := std.model
  let j := Emb.incl A B (by rw [hA,hB]; exact Basis.core_subset)
  let i := Emb.ofMap B X (f := a.f) (by rw [hB]; exact hu)
  exact tubeWord_of_factor hB i j a e (coreIso hA hB j rfl) (fun _ _ => rfl)

theorem Meridian.tubeWord (h : Meridian X u x) (std : HandleFacts)
    (hu : IsEmb u handle X.pts) : TubeWord X u x := by
  obtain ⟨D,a,e,hD,ha,rfl⟩ := h
  obtain ⟨B,hB⟩ := std.model
  let j := Emb.incl D B (by rw [hD,hB]; exact seam_subset_handle)
  let i := Emb.ofMap B X (f := u) (by rw [hB]; exact hu)
  have hj : Bijective j.π := Partner.iso_through_boundary (std.seamIso hB) j (by
    change IsDiff id D.pts (bd4 B.pts)
    rw [hD,hB,std.boundary]
    exact .id _)
  exact tubeWord_of_factor hB i j a e hj (fun _ hz => (ha (hD.le hz)).symm)

theorem Meridian.reflect (i : Emb X Y) (hi : Bijective i.π) (he : EqOn (i.f ∘ u) v seam)
    (hu : IsEmb u seam X.pts) {y : Y.π} (h : Meridian Y v y) :
    Meridian X u ((i.equiv hi).symm y) := by
  obtain ⟨D,j,e,hD,hj,rfl⟩ := h
  let k := Emb.ofMap D X (f := u) (by rw [hD]; exact hu)
  have eq : EqOn (i.comp k).f j.f D.pts := hD.symm ▸ (he.trans hj.symm)
  obtain ⟨w,hw⟩ := ((i.comp k).induced.congr eq).conjugate j.induced
  obtain ⟨z,rfl⟩ := hi.2 w
  refine ⟨D,⟨k.f,_,k.emb,k.induced.conj z⟩,e,hD,fun _ _ => rfl,?_⟩
  apply (i.equiv hi).injective
  rw [MulEquiv.apply_symm_apply]
  change i.π (z * k.π (e zGen) * z⁻¹) = _
  rw [map_mul,map_mul,map_inv,hw]
  rfl

namespace LinkData

variable {ι : Type} [Finite ι] (D : LinkData ι)

theorem hasBasis_of_cores (P : SurgeryInputs) (std : HandleFacts)
    (b : FreeGroup ι ≃* D.Y.π) (hb : ∀ j, Represents D.Y (D.v j) (b (FreeGroup.of j))) :
    D.HasBasis := by
  obtain ⟨i,hi,he,_⟩ := D.in_surgery P std
  exact ⟨b.trans (i.equiv hi).symm,fun j => Meridian.reflect i hi (he j) (D.peripheral j)
    (((hb j).tubeWord std (Partner.emb_region (D.surgery.old.emb j))).meridian std)⟩

theorem cores_of_basis (P : SurgeryInputs) (std : HandleFacts) (s : LinkShapes)
    (h : D.HasBasis) :
    ∃ b : FreeGroup ι ≃* D.Y.π, ∀ j, Represents D.Y (D.v j) (b (FreeGroup.of j)) := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨i,hi,he,_⟩ := D.in_surgery P std
  exact ⟨b.trans (i.equiv hi),fun j =>
    ((((hb j).map i).congr (he j)).tubeWord std
      (Partner.emb_region (D.surgery.old.emb j))).represents s.circle⟩

end LinkData
end Brunnian
