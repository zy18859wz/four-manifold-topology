module

public import Brunnian.DiskProduct.Extension
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# Moving a loop into the first piece of the product boundary

Write P for the union of X × S¹ and B × D² inside X × D². In the
application X is the disk with holes and B is its outer boundary.
A path whose endpoints are in X × S¹ can be moved into that piece,
fixing every point that was already there. During the motion its first
coordinate stays unchanged.
-/

@[expose] public section
noncomputable section
namespace Brunnian.DiskProduct
open Set Function unitInterval

abbrev Disk := ↥(Metric.closedBall (0 : ℂ) 1)

def edge : C(Circle,Disk) :=
  ⟨fun z => ⟨z.val,by rw [Metric.mem_closedBall,dist_zero_right,Circle.norm_coe]⟩,
    by apply Continuous.subtype_mk; exact continuous_subtype_val⟩

def segment (s : I) (z w : Disk) : Disk :=
  ⟨(1 - s.val) • z.val + s.val • w.val,convex_closedBall (0 : ℂ) 1 z.property w.property
    (sub_nonneg.mpr s.property.2) s.property.1 (sub_add_cancel _ _)⟩

theorem segment_same (s : I) (z : Disk) : segment s z z = z :=
  Subtype.ext (by change (1-s.val) • z.val + s.val • z.val = z.val
                  rw [← add_smul,sub_add_cancel,one_smul])

theorem segment_zero (z w : Disk) : segment 0 z w = z := Subtype.ext (by simp [segment])
theorem segment_one (z w : Disk) : segment 1 z w = w := Subtype.ext (by simp [segment])

variable {X : Type} [TopologicalSpace X]

abbrev P (B : Set X) := {p : X × Disk // p.1 ∈ B ∨ ‖p.2.val‖ = 1}

def first (B : Set X) : C(X × Circle,P B) :=
  ⟨fun p => ⟨(p.1,edge p.2),Or.inr (Circle.norm_coe p.2)⟩,
    (continuous_fst.prodMk (edge.continuous.comp continuous_snd)).subtype_mk _⟩

def boundary (B : Set X) : C(P B,X × Disk) :=
  ⟨Subtype.val,continuous_subtype_val⟩

def second (B : Set X) : C(B × Disk,P B) :=
  ⟨fun p => ⟨(p.1.val,p.2),Or.inl p.1.property⟩,
    (continuous_fst.subtype_val.prodMk continuous_snd).subtype_mk _⟩

theorem pieces (B : Set X) : range (boundary B) =
    (univ ×ˢ range edge) ∪ (B ×ˢ (univ : Set Disk)) := by
  ext p
  constructor
  · rintro ⟨⟨q,hq⟩,rfl⟩
    rcases hq with h|h
    · exact Or.inr ⟨h,trivial⟩
    · have e : q.2.val ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [Metric.mem_sphere,dist_zero_right,h]
      exact Or.inl ⟨trivial,⟨q.2.val,e⟩,rfl⟩
  · rintro (⟨_,z,h⟩|⟨h,_⟩)
    · exact ⟨⟨p,Or.inr (by rw [← h]; exact Circle.norm_coe z)⟩,rfl⟩
    · exact ⟨⟨p,Or.inl h⟩,rfl⟩

variable {B : Set X}

theorem straight {u v : P B} (p q : Path u v)
    (proj : ∀ t, (p t).val.1 = (q t).val.1)
    (allowed : ∀ t, (p t).val.1 ∈ B ∨ (p t).val.2 = (q t).val.2) :
    p.Homotopic q := by
  let F (r : I × I) := segment r.1 (p r.2).val.2 (q r.2).val.2
  have ok (r : I × I) : (p r.2).val.1 ∈ B ∨ ‖(F r).val‖ = 1 := by
    rcases allowed r.2 with h|h
    · exact Or.inl h
    · dsimp only [F]
      rw [← h,segment_same]
      exact (p r.2).property
  let H (r : I × I) : P B := ⟨((p r.2).val.1,F r),ok r⟩
  have c : Continuous F := by
    apply Continuous.subtype_mk
    fun_prop
  refine ⟨⟨⟨⟨H,?c₁⟩,?c₂,?c₃⟩,?c₄⟩⟩
  case c₁ => exact ((p.continuous.comp continuous_snd).subtype_val.fst.prodMk c).subtype_mk _
  case c₂ =>
    intro t
    exact Subtype.ext (Prod.ext rfl (segment_zero _ _))
  case c₃ =>
    intro t
    exact Subtype.ext (Prod.ext (proj t) (segment_one _ _))
  case c₄ =>
    intro s t ht
    have eq : p t = q t := by rcases ht with h|h <;> subst t <;> simp
    apply Subtype.ext
    exact Prod.ext rfl ((congrArg (segment s (p t).val.2)
      (congrArg (fun z : P B => z.val.2) eq.symm)).trans (segment_same _ _))

theorem push {a b : X × Circle} (p : Path (first B a) (first B b)) :
    ∃ q : Path a b, p.Homotopic (q.map (first B).continuous) := by
  obtain ⟨g,eq⟩ := circle_extension (fun t => (p t).val.2.val)
    p.continuous.subtype_val.snd.subtype_val
  have he (t : I) (x : X × Circle) (h : p t = first B x) :
      ((p t).val.1,g t) = x := by
    have e := eq t (by rw [h]; exact Circle.norm_coe x.2)
    rw [h] at e ⊢
    exact Prod.ext rfl (Subtype.ext e)
  let q : Path a b := ⟨⟨fun t => ((p t).val.1,g t),
    p.continuous.subtype_val.fst.prodMk g.continuous⟩,he _ _ p.source,he _ _ p.target⟩
  refine ⟨q,straight _ _ (fun _ => rfl) (fun t => ?_)⟩
  exact (p t).property.imp_right fun h => Subtype.ext (eq _ h).symm

theorem surjective_first (B : Set X) (a : X × Circle) :
    Surjective (FundamentalGroup.map (first B) a) := by
  intro g
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  obtain ⟨q,hq⟩ := push p
  exact ⟨FundamentalGroup.fromPath (.mk q),CategoryTheory.End.ext
    ((Path.Homotopic.Quotient.eq.mpr hq).symm.trans hp)⟩

end Brunnian.DiskProduct
