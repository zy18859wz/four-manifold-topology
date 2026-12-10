import ChainVIIPolygonKernel
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Extend circle isotopies across an ambient annulus while leaving a closed
protected set fixed. The normal width decreases continuously to zero at its
intersection with the core. A compact quotient handles these pinched fibers. -/
noncomputable section
open Set Function Topology
open scoped unitInterval
namespace EmbeddedSurfaces.Geometry.Labels.PinchedCollar
abbrev AllFamily (X : Type) [TopologicalSpace X] := Family (⊤ : Subgroup (X ≃ₜ X))
variable {Z X : Type} [TopologicalSpace Z] [CompactSpace Z]
  [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable (e : Z × ℝ → X) (emb : IsOpenEmbedding e) (w : C(Z,ℝ))

private def row (v : I) : ℝ := 2*v.val-1
private def weight (v : I) : I := ⟨1-|row v|,by
  obtain ⟨lower,upper⟩ := v.property; unfold row; constructor
  · apply sub_nonneg.mpr; rw [abs_le]; constructor <;> linarith
  · linarith [abs_nonneg (2*v.val-1)]⟩
private def cell (z : Z) (v : I) : X := e (z, w z*row v)
private def inside : Set X := e '' {p : Z × ℝ | |p.2| < w p.1}
include emb in
private theorem isOpen_inside : IsOpen (inside e w) :=
  emb.isOpenMap _ (isOpen_lt continuous_snd.abs (w.continuous.comp continuous_fst))

private theorem cell_out (wn : ∀ z, 0 ≤ w z) (z : Z) (v : I)
    (out : cell e w z v ∉ inside e w) : w z=0 ∨ weight v=0 := by
  by_cases wp : w z=0
  · exact Or.inl wp
  · right; apply Subtype.ext
    have pos := lt_of_le_of_ne (wn z) (Ne.symm wp)
    have upper : |row v| ≤ 1 := sub_nonneg.mp (weight v).property.1
    have lower : 1 ≤ |row v| := by
      by_contra! h
      apply out
      exact ⟨_,show |w z*row v| < w z by rw [abs_mul,abs_of_pos pos]; nlinarith [mul_pos pos (sub_pos.mpr h)],rfl⟩
    change 1-|row v|=0; rw [le_antisymm upper lower,sub_self]

private abbrev Cover := (Z × I) ⊕ ↥((inside e w)ᶜ)

private def cover (u : Cover e w) : X := Sum.elim (fun p => cell e w p.1 p.2) Subtype.val u

include emb in
private theorem cover_quotient (wn : ∀ z, 0 ≤ w z) : IsQuotientMap (cover e w) := by
  have : CompactSpace ↥((inside e w)ᶜ) := isCompact_iff_compactSpace.mp ((isOpen_inside e emb w).isClosed_compl.isCompact)
  have : CompactSpace (Cover e w) := inferInstanceAs (CompactSpace ((Z × I) ⊕ ↥((inside e w)ᶜ)))
  have hc : Continuous (cover e w) := by
    apply continuous_sumElim.mpr
    refine ⟨emb.continuous.comp (continuous_fst.prodMk ?_),continuous_subtype_val⟩
    exact (w.continuous.comp continuous_fst).mul (by unfold row;fun_prop)
  apply hc.isClosedMap.isQuotientMap hc
  intro x
  by_cases hx : x ∈ inside e w
  · obtain ⟨⟨z,t⟩,ht,rfl⟩ := hx
    change |t|<w z at ht
    have pos := (abs_nonneg t).trans_lt ht
    let u : I := ⟨(t/w z + 1)/2,by
      obtain ⟨a,b⟩:=abs_lt.mp ht
      have xl := (lt_div_iff₀ pos).mpr (show (-1)*w z<t by linarith)
      have xu := (div_lt_iff₀ pos).mpr (show t<1*w z by linarith)
      constructor <;> linarith⟩
    refine ⟨Sum.inl (z,u),?_⟩
    change e (z,w z*(2*((t/w z+1)/2)-1))=e (z,t)
    congr 2
    field_simp [pos.ne']; ring
  · exact ⟨Sum.inr ⟨_,hx⟩,rfl⟩

private def move (A : AllFamily Z) (t : I) (p : Cover e w) : X :=
  Sum.elim (fun q => cell e w ((A.atTime (t*weight q.2)).val q.1) q.2) Subtype.val p

include emb in
private theorem move_cont (A : AllFamily Z) : Continuous (fun p : I × Cover e w => move e w A p.1 p.2) := by
  let H := Homeomorph.prodSumDistrib (X:=I) (Y:=Z×I) (Z:=↥((inside e w)ᶜ))
  have fw : Continuous (fun p : I×(Z×I) => (A.atTime (p.1*weight p.2.2)).val p.2.1) := by
    have hw : Continuous weight := by
      apply Continuous.subtype_mk; unfold row; fun_prop
    exact A.forward.comp ((continuous_fst.mul (hw.comp (continuous_snd.comp continuous_snd))).prodMk
      (continuous_fst.comp continuous_snd))
  let G := Sum.elim (fun p : I×(Z×I) => cell e w ((A.atTime (p.1*weight p.2.2)).val p.2.1) p.2.2)
    (fun p : I×↥((inside e w)ᶜ) => p.2.val)
  have cg : Continuous G := by
    apply continuous_sumElim.mpr
    refine ⟨emb.continuous.comp (fw.prodMk ((w.continuous.comp fw).mul ?_)),by fun_prop⟩
    unfold row; fun_prop
  exact (cg.comp H.continuous).congr (by rintro ⟨t,u|u⟩ <;> rfl)

private theorem cell_fixed (A : AllFamily Z) (id0 : (A.atTime 0).val=1)
    (anchor : ∀ t z, w z=0 → (A.atTime t).val z=z) (wn : ∀ z,0≤w z)
    (t : I) (z : Z) (v : I) (hy : cell e w z v ∉ inside e w) :
    cell e w ((A.atTime (t*weight v)).val z) v = cell e w z v := by
  rcases cell_out e w wn z v hy with h|h
  · rw [anchor _ _ h]
  · rw [h,mul_zero,id0]; rfl

include emb in
private theorem moved (A : AllFamily Z) (id0 : (A.atTime 0).val=1)
    (anchor : ∀ t z, w z=0 → (A.atTime t).val z=z) (wn : ∀ z,0≤w z) :
    ∃ F : C(I×X,X), ∀ t p, F (t,cover e w p)=move e w A t p := by
  have cq := cover_quotient e emb w wn
  let pre (x : X) := (cq.surjective x).choose
  have hpre (x : X) : cover e w (pre x)=x := (cq.surjective x).choose_spec
  have fiber (t : I) (p q : Cover e w) (he : cover e w p=cover e w q) :
      move e w A t p=move e w A t q := by
    rcases p with ⟨z,u⟩|p <;> rcases q with ⟨v,s⟩|q
    · have e' := emb.injective (show e (z,w z*row u)=e (v,w v*row s) from he)
      have ez : z=v := congrArg Prod.fst e'; subst v
      by_cases hz : w z=0
      · change cell e w _ u=cell e w _ s; rw [anchor _ _ hz,anchor _ _ hz]; exact he
      · have hr := mul_left_cancel₀ hz (show w z*row u=w z*row s from congrArg Prod.snd e')
        have eu : u=s := Subtype.ext (by unfold row at hr; linarith)
        rw [eu]
    · change cell e w z u=q.val at he
      exact (cell_fixed e w A id0 anchor wn t z u (he.symm ▸ q.property)).trans he
    · change p.val=cell e w v s at he
      exact he.trans (cell_fixed e w A id0 anchor wn t v s (he ▸ p.property)).symm
    · exact he
  let F (p : I×X) := move e w A p.1 (pre p.2)
  have eval (t p) : F (t,cover e w p)=move e w A t p := fiber t _ _ (hpre _)
  refine ⟨⟨F,?_⟩,eval⟩
  apply cq.continuous_lift_prod_right
  exact (move_cont e emb w A).congr (fun p => (eval p.1 p.2).symm)

include emb in
theorem extend (A : AllFamily Z) (id0 : (A.atTime 0).val=1)
    (anchor : ∀ t z, w z=0 → (A.atTime t).val z=z) (wn : ∀ z,0≤w z) :
    ∃ H : AllFamily X, (H.atTime 0).val=1 ∧
      (∀ t z, (H.atTime t).val (e (z,0))=e ((A.atTime t).val z,0)) ∧
      (∀ t x, x ∉ inside e w → (H.atTime t).val x=x) := by
  obtain ⟨F,hF⟩:=moved e emb w A id0 anchor wn
  have inv0 : (A.inv.atTime 0).val=1 := by change (A.atTime 0).val⁻¹=1; rw [id0,inv_one]
  have invAnchor (t z) (h : w z=0) : (A.inv.atTime t).val z=z :=
    (A.atTime t).val.symm_apply_eq.mpr (anchor t z h).symm
  obtain ⟨G,hG⟩:=moved e emb w A.inv inv0 invAnchor wn
  have cellF (t z u) := hF t (Sum.inl (z,u))
  have cellG (t z u) := hG t (Sum.inl (z,u))
  have offF (t) (x : ↥((inside e w)ᶜ)) := hF t (Sum.inr x)
  have offG (t) (x : ↥((inside e w)ᶜ)) := hG t (Sum.inr x)
  change ∀ t z u, F (t,cell e w z u)=cell e w ((A.atTime (t*weight u)).val z) u at cellF
  change ∀ t z u, G (t,cell e w z u)=cell e w ((A.atTime (t*weight u)).val.symm z) u at cellG
  change ∀ t (x : ↥((inside e w)ᶜ)), F (t,x.val)=x.val at offF
  change ∀ t (x : ↥((inside e w)ᶜ)), G (t,x.val)=x.val at offG
  have sur := (cover_quotient e emb w wn).surjective
  let H : AllFamily X := {
    atTime t := ⟨{
      toFun x := F (t,x), invFun x := G (t,x)
      left_inv x := by
        obtain ⟨⟨z,u⟩|x,rfl⟩:=sur x
        · exact (congrArg (fun p => G (t,p)) (cellF t z u)).trans ((cellG ..).trans
            (congrArg (fun p => cell e w p u) ((A.atTime _).val.symm_apply_apply z)))
        · exact (congrArg (fun p => G (t,p)) (offF t x)).trans (offG t x)
      right_inv x := by
        obtain ⟨⟨z,u⟩|x,rfl⟩:=sur x
        · exact (congrArg (fun p => F (t,p)) (cellG t z u)).trans ((cellF ..).trans
            (congrArg (fun p => cell e w p u) ((A.atTime _).val.apply_symm_apply z)))
        · exact (congrArg (fun p => F (t,p)) (offG t x)).trans (offF t x)
      continuous_toFun := F.continuous.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := G.continuous.comp (continuous_const.prodMk continuous_id)},Subgroup.mem_top _⟩
    forward := F.continuous, backward := G.continuous }
  refine ⟨H,?_,?_,fun t x h => offF t ⟨x,h⟩⟩
  · ext x
    obtain ⟨⟨z,u⟩|x,rfl⟩:=sur x
    · change F (0,cell e w z u)=cell e w z u
      simpa only [zero_mul,id0,Homeomorph.one_apply] using cellF 0 z u
    · exact offF 0 x
  · intro t z
    let mid : I := ⟨1/2,by constructor <;> norm_num⟩
    have r : row mid=0 := by norm_num [row,mid]
    have a : weight mid=1 := Subtype.ext (by change 1-|row mid|=1; rw [r,abs_zero,sub_zero])
    change F (t,e (z,0)) = _
    simpa only [cell,r,a,mul_one,mul_zero] using cellF t z mid

#print axioms extend

/-- Extend a compact core isotopy relative to a closed subset of the
ambient manifold, assuming that it fixes its intersection with the core. -/
theorem extend_relative {C : Type} [PseudoMetricSpace C] [CompactSpace C] [Nonempty C]
    (j : C×ℝ → X) (he : IsOpenEmbedding j) (K : Set X) (closed : IsClosed K)
    (A : AllFamily C) (id0 : (A.atTime 0).val=1)
    (rel : ∀ t z, j (z,0) ∈ K → (A.atTime t).val z=z) :
    ∃ H : AllFamily X, (H.atTime 0).val=1 ∧
      (∀ t z, (H.atTime t).val (j (z,0))=j ((A.atTime t).val z,0)) ∧
      (∀ t, ∀ x ∈ K, (H.atTime t).val x=x) := by
  let L := (j ⁻¹' K) ∪ {p : C×ℝ | 1≤|p.2|}
  have cl : IsClosed L := (closed.preimage he.continuous).union (isClosed_le continuous_const continuous_snd.abs)
  obtain ⟨a⟩ := ‹Nonempty C›
  have ne : L.Nonempty := ⟨(a,1),Or.inr (by norm_num)⟩
  let width : C(C,ℝ) := ⟨fun z => Metric.infDist (z,0) L,
    (Metric.continuous_infDist_pt L).comp (continuous_id.prodMk continuous_const)⟩
  obtain ⟨H,h0,hc,hk⟩ := extend j he width A id0 (fun t z h => rel t z (by
    have mem := (cl.mem_iff_infDist_zero ne).mpr h
    rcases mem with good|bad
    · exact good
    · norm_num at bad)) (fun _ => Metric.infDist_nonneg)
  refine ⟨H,h0,hc,fun t x hx => hk t x ?_⟩
  rintro ⟨⟨z,r⟩,lt,rfl⟩
  have mem : (z,r) ∈ L := Or.inl hx
  have hd := Metric.infDist_le_dist_of_mem (x := (z,(0:ℝ))) mem
  rw [dist_prod_same_left,Real.dist_eq,zero_sub,abs_neg] at hd
  exact (not_lt.mpr hd) lt

#print axioms extend_relative
end EmbeddedSurfaces.Geometry.Labels.PinchedCollar
