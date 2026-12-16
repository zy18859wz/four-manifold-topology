module

public import Brunnian.Partner.ExtendHalf
public import Brunnian.Geometry.Pieces
public import Brunnian.Basis.Morse

/-! # Straightening an embedded full-dimensional submanifold at a face -/

@[expose] public section
noncomputable section
namespace Brunnian.Partner

open Set Function

variable {n : ℕ} {x : V} {X A U : Region}

/-- Restrict the half-space chart so the ambient chart is defined. -/
theorem nested_chart (ha : ModeledAt A (half n) x)
    (hu : IsOpen U) (hxu : x ∈ U) :
    ∃ D Q : Region, IsOpen D ∧ IsOpen Q ∧ x ∈ D ∧ D ⊆ U ∧
      ∃ h, IsDiff h (A ∩ D) (half n ∩ Q) := by
  obtain ⟨O,P,ho,hp,hxO,h,hh⟩ := ha
  obtain ⟨W,hw,d⟩ := Morse.restrict_source hh hu
  rw [inter_assoc,inter_assoc] at d
  exact ⟨_,_,ho.inter hu,hp.inter hw,⟨hxO,hxu⟩,inter_subset_right,h,d⟩

/-- The ambient chart and the embedded chart admit a common refinement.
In the new ambient coordinates the smaller region is the entire half-space. -/
theorem flatten (hn : 1 ≤ n) (sub : A ⊆ X) (ha : x ∈ A)
    (m : ModeledAt A (half n) x) (hx : x ∈ inside n X) :
    ∃ T O : Region, IsOpen T ∧ IsOpen O ∧ x ∈ T ∧
      ∃ f, IsDiff f (X ∩ T) (plane n ∩ O) ∧ f '' (A ∩ T) = half n ∩ O := by
  obtain ⟨_,U,V',hu,hv,hxU,k,hk⟩ := hx
  obtain ⟨D,Q,hd,hq,hxD,du,h,hh⟩ := nested_chart m hu hxU
  have asub : A ∩ D ⊆ X ∩ U := inter_subset_inter sub du
  obtain ⟨l,hl,lh,_⟩ := hh.inverse_exists
  have hf : IsEmb (k ∘ l) (half n ∩ Q) (plane n) :=
    (hk.toIsEmb.restrict asub (fun _ hy => (hk.maps (asub hy)).1)).comp hl.toIsEmb
  have hxD' : x ∈ A ∩ D := ⟨ha,hxD⟩
  obtain ⟨p,W,Z,hw,hz,hxW,wq,hp,fit⟩ := extend_half hn hq (hh.maps hxD') hf
  obtain ⟨q,hq',qp,pq⟩ := hp.inverse_exists
  have px : p (h x) = k x :=
    (fit ⟨(hh.maps hxD').1,hxW⟩).trans (congrArg k (lh hxD'))
  have xz : k x ∈ Z := by
    rw [← px]
    exact (hp.maps ⟨(hh.maps hxD').1.1,hxW⟩).2
  obtain ⟨B,hb,eb,hkB⟩ := Morse.restrict_target hk hz
  obtain ⟨N,hn',hqN⟩ := Morse.restrict_source hq' hv
  rw [inter_right_comm (plane n) V' Z] at hkB
  have g := hqN.comp hkB
  obtain ⟨L,hL,el,_⟩ := Morse.restrict_target hh hw
  obtain ⟨R,hR,gR⟩ := Morse.restrict_source g (hd.inter hL)
  have hxB := (eb x (asub hxD')).mpr xz
  have hxL := (el x hxD').mpr hxW
  let T := (U ∩ B) ∩ (D ∩ L)
  let O := (W ∩ N) ∩ R
  have gt : IsDiff (q ∘ k) (X ∩ T) (plane n ∩ O) := by
    unfold T O
    simpa only [inter_assoc] using gR
  refine ⟨T,O,(hu.inter hb).inter (hd.inter hL),(hw.inter hn').inter hR,
    ⟨⟨hxU,hxB⟩,hxD,hxL⟩,_,gt,?_⟩
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    have a : y ∈ A ∩ D := ⟨hy.1,hy.2.2.1⟩
    have b : h y ∈ half n ∩ W := ⟨(hh.maps a).1,(el y a).mp hy.2.2.2⟩
    have e : p (h y) = k y := (fit b).trans (congrArg k (lh a))
    refine ⟨?_,(gt.maps ⟨sub hy.1,hy.2⟩).2⟩
    rw [comp_apply,← e,qp ⟨b.1.1,b.2⟩]
    exact b.1
  · intro hz'
    obtain ⟨y,hy,rfl⟩ := gt.onto ⟨hz'.1.1,hz'.2⟩
    have a : y ∈ X ∩ U := ⟨hy.1,hy.2.1.1⟩
    have b : q (k y) ∈ half n ∩ W := ⟨hz'.1,hz'.2.1.1⟩
    have lsub := hl.maps ⟨b.1,wq b.2⟩
    have e : k (l (q (k y))) = k y :=
      (fit b).symm.trans (pq ⟨(hk.maps a).1,(eb y a).mp hy.2.1.2⟩)
    exact ⟨y,⟨hk.inj (asub lsub) a e ▸ lsub.1,hy.2⟩,rfl⟩

end Brunnian.Partner
