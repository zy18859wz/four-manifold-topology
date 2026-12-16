module

public import Brunnian.AtlasSpectrum.Loops
public import Brunnian.AtlasSpectrum.Transfer

/-!
# Definition 4.2 in singular homology

All basepoints and loop representatives are allowed. A single arbitrary
basepoint suffices, and the computation in any embedded model gives the
same set of signed pairs after transport by singular homology.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying
open Set Function Multiplicative Integral

variable {E : Type} [TopologicalSpace E] {A : Atlas 4 E} {d : ℕ}

theorem LoopClass.congr {x : E} {g : FundamentalGroup E x} {v w : Singular E}
    (h : LoopClass g v) (he : Signed (ofAdd w) (ofAdd v)) : LoopClass g w := by
  obtain ⟨p,c,hp,h⟩ := h
  exact ⟨p,c,hp,he.trans h⟩

/-- A degree and the signed pair in the first singular homology group
of the given manifold. The test itself only uses charts, coverings,
group maps, and the homology class of a continuous loop. -/
def Atlas.cyclic (A : Atlas 4 E) : Set (Set (Singular E) × ℕ) :=
  {z | ∃ (x : E) (y : FundamentalGroup E x) (v : Singular E),
    z.1 = signed v ∧ LoopClass y v ∧ A.Test x y z.2}

namespace Realization
variable (P : Realization A) (W : Whitney) (H : FirstHurewicz)

theorem loopTest_iff (x : E) (v : Singular E) :
    (∃ y, LoopClass y v ∧ A.Test x y d) ↔
      A.Detects x ((P.hurewicz H x).symm (ofAdd v)) d := by
  apply exists_congr
  intro y
  rw [P.loopClass_iff H,← Signed.map_iff (P.hurewicz H x)
    (x := (P.hurewicz H x).symm (ofAdd v)),MulEquiv.apply_symm_apply]

theorem hurewicz_symm (x : E) (v : P.body.H₁) :
    (P.hurewicz H x).symm (ofAdd (P.singIso v)) =
      P.abIso x ((H.iso P.body).symm (ofAdd v)) := by
  apply (P.hurewicz H x).injective
  rw [MulEquiv.apply_symm_apply,P.hurewicz_abIso,MulEquiv.apply_symm_apply]
  rfl

include W H in
theorem mem_cyclic_iff (v : P.body.H₁) (d : ℕ) :
    (signed (P.singIso v),d) ∈ A.cyclic ↔ (signed v,d) ∈ Integral.cyclic H P.body := by
  have eq (x : E) : (∃ y, LoopClass y (P.singIso v) ∧ A.Test x y d) ↔
      (signed v,d) ∈ Integral.cyclic H P.body := by
    rw [P.loopTest_iff H,P.hurewicz_symm H,P.detects_iff W,Integral.mem_cyclic]
  constructor
  · rintro ⟨x,y,w,he,hv,ht⟩
    exact (eq x).mp ⟨y,hv.congr (signed_eq_iff.mp he),ht⟩
  · intro h
    obtain ⟨x⟩ := P.nonempty
    obtain ⟨y,hy⟩ := (eq x).mpr h
    exact ⟨x,y,_,rfl,hy⟩

include W in
theorem cyclic_at (x : E) (v : Singular E) (d : ℕ) :
    (signed v,d) ∈ A.cyclic ↔ A.Detects x ((P.hurewicz H x).symm (ofAdd v)) d := by
  obtain ⟨w,rfl⟩ := P.singIso.surjective v
  rw [P.mem_cyclic_iff W H,Integral.mem_cyclic,P.hurewicz_symm,P.detects_iff W]

include W in
theorem singularCyclic_eq : A.cyclic =
    (fun z => (P.singIso '' z.1,z.2)) '' Integral.cyclic H P.body := by
  have im (v : P.body.H₁) : P.singIso '' signed v = signed (P.singIso v) := by
    simp [signed]
  ext ⟨s,d⟩
  constructor
  · intro h
    obtain ⟨x,y,w,he,hv,ht⟩ := h
    obtain ⟨v,rfl⟩ := P.singIso.surjective w
    refine ⟨(signed v,d),(P.mem_cyclic_iff W H v d).mp ⟨x,y,_,rfl,hv,ht⟩,?_⟩
    exact Prod.ext ((im v).trans he.symm) rfl
  · rintro ⟨⟨t,k⟩,⟨v,hv,hd⟩,e⟩
    change t = signed v at hv
    subst t
    have z := (P.mem_cyclic_iff W H v k).mpr ⟨v,rfl,hd⟩
    rw [← e]
    change (P.singIso '' signed v,k) ∈ A.cyclic
    rwa [im]

include P W H in
theorem cyclic_primitive {v : Singular E} (h : (signed v,d) ∈ A.cyclic) :
    Primitive v := by
  obtain ⟨w,rfl⟩ := P.singIso.surjective v
  obtain ⟨l,hl⟩ := Integral.primitive H ((P.mem_cyclic_iff W H w d).mp h)
  exact ⟨l.comp P.singIso.symm.toAddMonoidHom,
    (congrArg l (P.singIso.symm_apply_apply w)).trans hl⟩

end Realization
end Brunnian.Classifying
