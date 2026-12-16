module

public import Brunnian.Bing.Dual
public import Brunnian.Bing.Bicollars
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Evaluating a single passage

A nonzero derivative of the normal coordinate forces opposite signs
at nearby endpoints. Restrict the arc to a small interval inside the
bicollar. The two tails lie entirely in the common open region and
their based path classes are trivial.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing
open Set Function Topology Filter

theorem isolate {a b t s : ℝ} {f : ℝ → ℝ} (deriv : HasDerivAt f s t)
    (nz : s ≠ 0) (zero : f t = 0) (ht : t ∈ Ioo a b) {W : Set ℝ} (hw : W ∈ 𝓝 t) :
    ∃ c d, a < c ∧ c < t ∧ t < d ∧ d < b ∧ Icc c d ⊆ W ∧
      s * f c < 0 ∧ 0 < s * f d := by
  have positive : 0 < s*s := by rw [← sq];exact sq_pos_of_ne_zero nz
  have hs : ∀ᶠ u in 𝓝[≠] t, 0 < s * slope f t u :=
    (deriv.tendsto_slope.const_mul s).eventually (lt_mem_nhds positive)
  rw [eventually_nhdsWithin_iff] at hs
  have together : W ∩ Ioo a b ∩ {u | u ≠ t → 0 < s * slope f t u} ∈ 𝓝 t :=
    inter_mem (inter_mem hw (isOpen_Ioo.mem_nhds ht)) hs
  obtain ⟨l,r,ht',sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp together
  obtain ⟨c,hc,ct⟩ := exists_between ht'.1
  obtain ⟨d,td,hd⟩ := exists_between ht'.2
  have left := sub (show c ∈ Ioo l r from ⟨hc,ct.trans ht'.2⟩)
  have right := sub (show d ∈ Ioo l r from ⟨ht'.1.trans td,hd⟩)
  have lc := left.2 ct.ne
  have rd := right.2 td.ne'
  rw [slope_def_field,zero,sub_zero,← mul_div_assoc] at lc rd
  refine ⟨c,d,left.1.2.1,ct,td,right.1.2.2,fun u hu =>
    (sub ⟨hc.trans_le hu.1,hu.2.trans_lt hd⟩).1.1,?_,?_⟩
  · exact ((div_pos_iff.mp lc).resolve_left (fun h => (sub_neg.mpr ct).not_gt h.2)).1
  · exact ((div_pos_iff.mp rd).resolve_right (fun h => (sub_pos.mpr td).not_gt h.2)).1

theorem segment_in {a b : ℝ} (h : a ≤ b) (t : unitInterval) :
    segment b a t ∈ Icc a b := by
  change a ≤ (1-t.val)*b+t.val*a ∧ (1-t.val)*b+t.val*a ≤ b
  constructor <;> nlinarith [t.property.1,t.property.2]

variable {X : Four} {ι : Type} [Finite ι]
  {B : ι → Region} {F : ι → V → ℝ} {N : ι → Set X.pts} {δ : Basings X} {g : ι → X.π}

theorem Bicollars.single_pass (H : Bicollars X B F N)
    (simple : IsSimplyConnected (outside X B)) (closed : ∀ i, IsClosed (B i))
    (r : (H.cover simple closed).Reads δ g)
    {γ : C(ℝ,X.pts)} {i : ι} {a b t s : ℝ} (h : SinglePass B F γ i a b t s) :
    arc δ γ a b = if 0 < s then g i else (g i)⁻¹ := by
  let C := H.cover simple closed
  have hit := (h.hit i t (Ioo_subset_Icc_self h.inside)).mpr ⟨rfl,rfl⟩
  have hN := H.around i (γ t) hit
  have zero := (H.level i _ hN).mpr hit
  obtain ⟨c,d,ac,ct,td,db,sub,lc,rd⟩ := isolate h.transverse h.nonzero zero h.inside
    (((H.opened i).preimage γ.continuous).mem_nhds hN)
  have cd := ct.trans td
  have same {u : ℝ} (hu : u ∈ Icc a b) (hne : u ≠ t) : γ u ∈ C.U :=
    fun j hj => hne (((h.hit j u hu).mp hj).2)
  have left : arc δ γ a c = 1 := by
    apply r.base
    rintro _ ⟨z,rfl⟩
    have hz := segment_in ac.le z
    exact same ⟨hz.1,hz.2.trans (cd.trans db).le⟩ (hz.2.trans_lt ct).ne
  have right : arc δ γ d b = 1 := by
    apply r.base
    rintro _ ⟨z,rfl⟩
    have hz := segment_in db.le z
    exact same ⟨(ac.trans cd).le.trans hz.1,hz.2⟩ (td.trans_le hz.1).ne'
  have mid : arc δ γ c d = (C.tag g i (γ c))⁻¹ * C.tag g i (γ d) := by
    apply r.across
    rintro _ ⟨z,rfl⟩
    exact sub (segment_in cd.le z)
  rw [split_arc δ γ a c,split_arc δ γ c d,left,right,mid,one_mul,mul_one]
  have cn : γ c ∈ N i := sub (left_mem_Icc.mpr cd.le)
  have dn : γ d ∈ N i := sub (right_mem_Icc.mpr cd.le)
  rcases lt_or_gt_of_ne h.nonzero with hs|hs
  · have mc : γ c ∈ C.P i := ⟨cn,(mul_neg_iff.mp lc).resolve_left
      (fun h => hs.not_gt h.1) |>.2⟩
    have md : γ d ∉ C.P i := fun k => (mul_neg_of_neg_of_pos hs k.2).not_gt rd
    rw [ite_eq_right hs.not_gt,CutCover.tag,CutCover.tag,ite_eq_left mc,ite_eq_right md,mul_one]
  · have mc : γ c ∉ C.P i := fun k => (mul_pos hs k.2).not_gt lc
    have md : γ d ∈ C.P i := ⟨dn,(mul_pos_iff_of_pos_left hs).mp rd⟩
    rw [ite_eq_left hs,CutCover.tag,CutCover.tag,ite_eq_right mc,ite_eq_left md,inv_one,one_mul]

end Brunnian.Bing
