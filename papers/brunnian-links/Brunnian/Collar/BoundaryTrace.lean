module

public import Brunnian.Collar.Basic
public import Brunnian.Topological.Classification
public import Brunnian.Branched.Germs

/-!
# Extending a collar by a prescribed boundary track

Positive heights use the original continuous map. Negative heights
use the homotopy, in the reverse direction, so that the two closed
pieces agree on the height-zero slice.
-/

@[expose] public section
noncomputable section
namespace Brunnian.SmoothCollar
open Set Function ContinuousMap

variable {A B : Four} {D : Body 3} (d : SmoothCollar A)

def extended (A : Four) := Icc (-1 : ℝ) 1 ×ˢ bd4 A.pts

theorem boundary_trace (i : Emb D A) (m : D.pts = bd4 A.pts) (hi : i.f = id)
    (ca : A.Compact) (F : C(A.pts,B.pts)) (b : C(D.pts,B.pts))
    (h : (F.comp i.emb.map).Homotopic b) :
    ∃ K : ℝ × V → B.pts, ContinuousOn K (extended A) ∧
      (∀ w, ∀ a : A.pts, w ∈ collarDomain A → d.c w = a.val → K w = F a) ∧
      ∀ x : D.pts, K (-1,x.val) = b x := by
  classical
  obtain ⟨H⟩ := h
  let P (x : V) := if h : x ∈ A.pts then F ⟨x,h⟩ else B.base
  have p (x : A.pts) : P x.val = F x := dite_eq_left x.property
  have cp : ContinuousOn P A.pts := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact F.continuous.congr (fun x => (p x).symm)
  let N (z : ℝ × V) := if a : -z.1 ∈ Times ∧ z.2 ∈ D.pts then
    H (⟨-z.1,a.1⟩,⟨z.2,a.2⟩) else B.base
  let C := Icc (-1 : ℝ) 0 ×ˢ bd4 A.pts
  have neg (z : C) : -z.val.1 ∈ Times ∧ z.val.2 ∈ D.pts :=
    ⟨⟨neg_nonneg.mpr z.property.1.2,by linarith [z.property.1.1]⟩,
      m.ge z.property.2⟩
  have cn : ContinuousOn N C := by
    rw [continuousOn_iff_continuous_domRestrict]
    let u (z : C) : unitInterval × D.pts :=
      (⟨-z.val.1,(neg z).1⟩,⟨z.val.2,(neg z).2⟩)
    have cu : Continuous u := by unfold u; fun_prop
    apply (H.continuous.comp cu).congr
    intro z
    change H (u z) = N z.val
    unfold N
    rw [dite_eq_left (neg z)]
  let K (z : ℝ × V) := if z.1 < 0 then N z else P (d.c z)
  have kn : EqOn K N C := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    rcases ht.2.lt_or_eq with q | q
    · exact ite_eq_left q
    change t = 0 at q
    change x ∈ bd4 A.pts at hx
    subst t
    let y : D.pts := ⟨x,m.ge hx⟩
    have e : (i.emb.map y).val = x := by rw [IsEmb.map_val,hi]; rfl
    simp only [K,lt_self_iff_false,ite_false,N,neg_zero,d.zero x hx]
    rw [dite_eq_left (show (0 : ℝ) ∈ Times ∧ x ∈ D.pts from ⟨left_mem_Icc.mpr zero_le_one,m.ge hx⟩)]
    exact ((congrArg P e.symm).trans (p (i.emb.map y))).trans (H.map_zero_left y).symm
  have kp : EqOn K (P ∘ d.c) (collarDomain A) :=
    fun _ hw => ite_eq_right (not_lt_of_ge hw.1.1)
  refine ⟨K,?_,fun w a hw e => (kp hw).trans ((congrArg P e).trans (p a)),?_⟩
  · have ce : C ∪ collarDomain A = extended A := by
      unfold C collarDomain extended
      rw [← union_prod]
      rw [Icc_union_Icc_eq_Icc (by norm_num : (-1:ℝ) ≤ 0) zero_le_one]
    have cb := (Branched.closed_face A.manifold ca).isClosed
    rw [← ce]
    exact (cn.congr kn).union_of_isClosed
      ((cp.comp d.smooth.continuousOn d.maps).congr kp) (isClosed_Icc.prod cb) (isClosed_Icc.prod cb)
  · intro x
    have hx : ((-1 : ℝ),x.val) ∈ C := ⟨⟨le_rfl,by norm_num⟩,m.le x.property⟩
    rw [kn hx]
    simp only [N,neg_neg]
    rw [dite_eq_left (show (1 : ℝ) ∈ Times ∧ x.val ∈ D.pts from
      ⟨right_mem_Icc.mpr zero_le_one,x.property⟩)]
    exact H.map_one_left x

end Brunnian.SmoothCollar
