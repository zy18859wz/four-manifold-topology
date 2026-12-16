module

public import Brunnian.Links.OrientationFrame

/-!
# Extending an orientation over open charts

An oriented piece and disjoint framed charts cover the manifold, with
each chart meeting the oriented interior in a connected set. The sign
of the given volume on the chart frame is constant on this intersection.
A continuous selection in the corresponding open half-spaces extends
the volume, keeping it unchanged off the charts.
-/

@[expose] public section
noncomputable section
namespace Brunnian.SurgeryOrientation
open Set Function Filter Topology

variable {ι : Type} {X Y U : Region} {H : ι → Region} {x : V}

theorem continuous_form (a : V → Form) (c : ∀ v, ContinuousOn (fun x => a x v) U)
    (f : V → Vectors) (hf : ∀ i, ContinuousOn (fun x => f x i) U) :
    ContinuousOn (fun x => a x (f x)) U := by
  simp_rw [form_expansion (a _) (f _)]
  refine continuousOn_finsetSum _ fun r _ => ?_
  have h : ContinuousOn (fun x => ∏ i, f x i (r i)) U :=
    continuousOn_finsetProd _ fun i _ => (continuous_apply (r i)).comp_continuousOn (hf i)
  exact h.smul (c _)

theorem Frame.sign (p : Frame Y U) (sub : X ⊆ Y) (ω : Orientation X)
    (conn : IsPreconnected (int4 X ∩ U)) :
    ∃ s : ℝ, s ≠ 0 ∧ ∀ x ∈ int4 X ∩ U, 0 < s * ω.volume x (p.field x) := by
  let f := fun x => ω.volume x (p.field x)
  have c : ContinuousOn f (int4 X ∩ U) :=
    continuous_form ω.volume (fun v => (ω.continuous v).mono inter_subset_left) p.field
      (fun i => (p.cont i).mono inter_subset_right)
  have h (x : V) (hx : x ∈ int4 X ∩ U) : f x ≠ 0 := by
    obtain ⟨v,hv,nz⟩ := ω.nonzero x hx.1
    exact p.detects x hx.2 _ v (fun i => velocity_mono sub (hv i)) nz
  by_cases e : ∃ x ∈ int4 X ∩ U, 0 < f x
  · obtain ⟨x,hx,hp⟩ := e
    refine ⟨1,one_ne_zero,fun y hy => ?_⟩
    rw [one_mul]
    by_contra! hn
    obtain ⟨z,hz,hz'⟩ := conn.intermediate_value hy hx c (show (0:ℝ) ∈ Icc (f y) (f x) from
      ⟨hn,hp.le⟩)
    exact h z hz hz'
  · refine ⟨-1,neg_ne_zero.mpr one_ne_zero,fun y hy => ?_⟩
    have n : f y < 0 := lt_of_le_of_ne (le_of_not_gt (fun hp => e ⟨y,hy,hp⟩)) (h y hy)
    exact mul_pos_of_neg_of_neg (by norm_num) n

/-- Pointwise conditions on an ambient alternating form, viewed as a
function with the topology of pointwise convergence. -/
def admissible (ω : Orientation X) (p : ∀ i, Frame Y (H i)) (s : ι → ℝ) (x : V) :
    Set (Vectors → ℝ) :=
  {f | (∃ a : Form, ∀ v, f v = a v) ∧
    (x ∉ ⋃ i, H i → ∀ v, f v = ω.volume x v) ∧
    ∀ i, x ∈ H i → 0 < s i * f ((p i).field x)}

variable (ω : Orientation X) (p : ∀ i, Frame Y (H i)) (s : ι → ℝ)

theorem convex_admissible (x : V) : Convex ℝ (admissible ω p s x) := by
  rintro f ⟨⟨a,ea⟩,ef,hf⟩ g ⟨⟨b,eb⟩,eg,hg⟩ c d hc hd e
  refine ⟨⟨c • a + d • b,fun v => ?_⟩,fun h v => ?_,fun i hi => ?_⟩
  · change c * f v + d * g v = c * a v + d * b v
    rw [ea,eb]
  · change c * f v + d * g v = ω.volume x v
    rw [ef h,eg h,← add_mul,e,one_mul]
  · let v := (p i).field x
    change 0 < s i * (c * f v + d * g v)
    rw [mul_add,mul_left_comm (s i) c,mul_left_comm (s i) d]
    rcases hc.eq_or_lt with h|h
    · have t : d = 1 := by linarith
      rw [← h,zero_mul,zero_add,t,one_mul]
      exact hg i hi
    · exact add_pos_of_pos_of_nonneg (mul_pos h (hf i hi)) (mul_nonneg hd (hg i hi).le)

theorem local_admissible (cover : Y ⊆ int4 X ∪ ⋃ i, H i)
    (hx : IsOpen (Subtype.val ⁻¹' int4 X : Set Y))
    (hu : ∀ i, IsOpen (Subtype.val ⁻¹' H i : Set Y))
    (dis : Pairwise fun i j => Disjoint (H i) (H j))
    (ne : ∀ i, s i ≠ 0)
    (pos : ∀ i, ∀ x ∈ int4 X ∩ H i, 0 < s i * ω.volume x ((p i).field x)) (z : Y) :
    ∃ U ∈ 𝓝 z, ∃ g : Y → Vectors → ℝ,
      ContinuousOn g U ∧ ∀ y ∈ U, g y ∈ admissible ω p s y.val := by
  rcases cover z.property with a|a
  · refine ⟨_,hx.mem_nhds a,fun x v => ω.volume x.val v,continuousOn_pi.mpr ?_,?_⟩
    · exact fun v => (ω.continuous v).comp continuous_subtype_val.continuousOn (fun _ h => h)
    · exact fun y hy => ⟨⟨ω.volume y.val,fun _ => rfl⟩,fun _ _ => rfl,
        fun i hi => pos i y.val ⟨hy,hi⟩⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp a
  obtain ⟨b,eb⟩ := (p i).dual z.val hi
  let f := fun x => s i * (s i * b ((p i).field x))
  have c : ContinuousOn f (H i) := continuousOn_const.mul (continuousOn_const.mul
    (continuous_form (fun _ => b) (fun _ => continuousOn_const) _ (p i).cont))
  have h : 0 < f z.val := by
    dsimp only [f]
    rw [eb,mul_one]
    exact mul_self_pos.mpr (ne i)
  have c' : ContinuousOn (f ∘ Subtype.val) (Subtype.val ⁻¹' H i : Set Y) :=
    c.comp continuous_subtype_val.continuousOn (fun _ h => h)
  have a' : ∀ᶠ y in 𝓝 z, 0 < f y.val :=
    continuousAt_const.eventually_lt ((c' z hi).continuousAt ((hu i).mem_nhds hi)) h
  refine ⟨_,inter_mem ((hu i).mem_nhds hi) a',fun _ v => s i * b v,continuousOn_const,?_⟩
  intro y hy
  refine ⟨⟨s i • b,fun _ => rfl⟩,fun h => False.elim (h (mem_iUnion.mpr ⟨i,hy.1⟩)),?_⟩
  intro j hj
  have e : i = j := by_contra fun hn => disjoint_left.mp (dis hn) hy.1 hj
  subst j
  exact hy.2

theorem open_preimage {A : Region} (hA : IsOpen A) (e : X = Y ∩ A) :
    IsOpen (Subtype.val ⁻¹' X : Set Y) := by
  have eq : (Subtype.val ⁻¹' X : Set Y) = Subtype.val ⁻¹' A := by
    ext y
    exact (show y.val ∈ X ↔ y.val ∈ A from by rw [e,mem_inter_iff,and_iff_right y.property])
  rw [eq]
  exact hA.preimage continuous_subtype_val

include p in
/-- Extend the volume from an oriented piece using disjoint open charts.
Off these charts the ambient alternating forms themselves agree. -/
theorem extend (m : ManifoldDim 4 Y) (sub : X ⊆ Y)
    (cover : Y ⊆ int4 X ∪ ⋃ i, H i)
    (op : ∀ i, ∃ A, IsOpen A ∧ H i = Y ∩ A)
    (dis : Pairwise fun i j => Disjoint (H i) (H j))
    (conn : ∀ i, IsPreconnected (int4 X ∩ H i)) :
    ∃ η : Orientation Y, ∀ x ∈ Y \ ⋃ i, H i, ∀ v, η.volume x v = ω.volume x v := by
  classical
  obtain ⟨A,hA,eA⟩ := Partner.relative_inside sub m
  have hx : IsOpen (Subtype.val ⁻¹' int4 X : Set Y) := by
    exact open_preimage hA eA
  have hu (i : ι) : IsOpen (Subtype.val ⁻¹' H i : Set Y) := by
    obtain ⟨U,hU,eU⟩ := op i
    exact open_preimage hU eU
  choose t nt pos using fun i => (p i).sign sub ω (conn i)
  obtain ⟨g,hg⟩ := exists_continuous_forall_mem_convex_of_local
    (t := fun z : Y => admissible ω p t z.val) (fun z => convex_admissible ω p t z.val)
    (local_admissible ω p t cover hx hu dis nt pos)
  choose a ea using fun z => (hg z).1
  let b (x : V) : Form := if h : x ∈ Y then a ⟨x,h⟩ else 0
  have e (z : Y) (v : Vectors) : b z.val v = g z v := by
    rw [ea]
    simp [b,z.property]
  have off (x : V) (h : x ∈ Y \ ⋃ i, H i) (v : Vectors) : b x v = ω.volume x v :=
    (e ⟨x,h.1⟩ v).trans ((hg ⟨x,h.1⟩).2.1 h.2 v)
  refine ⟨⟨b,?_,?_⟩,off⟩
  · intro v
    have c : ContinuousOn (fun x => b x v) Y := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      exact ((continuous_apply v).comp g.continuous).congr (fun z => (e z v).symm)
    exact c.mono inside_subset
  · intro x hx
    by_cases h : x ∈ ⋃ i, H i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      refine ⟨(p i).field x,(p i).tangent x hi,fun hz => ?_⟩
      have eq : g ⟨x,hx.1⟩ ((p i).field x) = 0 := (e ⟨x,hx.1⟩ _).symm.trans hz
      have k := (hg ⟨x,hx.1⟩).2.2 i hi
      exact k.ne' ((congrArg (fun r => t i * r) eq).trans (mul_zero _))
    obtain ⟨v,hv,nz⟩ := ω.nonzero x ((cover hx.1).resolve_right h)
    exact ⟨v,fun i => velocity_mono sub (hv i),fun hz => nz ((off x ⟨hx.1,h⟩ _).symm.trans hz)⟩

end Brunnian.SurgeryOrientation
