import SurfaceConcordance.GraphSixCover

/-! Uniform collars from local homeomorphisms near compact zero sections.
No invariance of domain or regular neighbourhood theorem is needed. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild
open Set Topology
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {X Y A S T : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace A]

def HasBicollar (f : C(S,X)) : Prop :=
  ∃ U : Set ℝ, IsOpen U ∧ ∃ h : (0:ℝ) ∈ U, ∃ b : C(S × ↥U,X),
    IsOpenEmbedding b ∧ ∀ z, b (z,⟨0,h⟩) = f z

theorem open_near_compact [T2Space Y] {p : X → Y}
    (hp : IsLocalHomeomorph p) {K : Set X} (hk : IsCompact K) (hi : InjOn p K) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ InjOn p U := by
  let good : Set (X × X) := {z | p z.1 = p z.2 → z.1 = z.2}
  have op : IsOpen good := by
    rw [isOpen_iff_forall_mem_open]
    rintro ⟨x,y⟩ h
    by_cases e : p x = p y
    · have a : x = y := h e
      subst y
      obtain ⟨U,ou,hu,inj⟩ := hp.isLocallyInjective x
      exact ⟨U ×ˢ U,fun _ hz => fun he => inj hz.1 hz.2 he,ou.prod ou,hu,hu⟩
    · have k := isClosed_eq (hp.continuous.comp (continuous_fst (Y:=X)))
          (hp.continuous.comp continuous_snd)
      exact ⟨_,fun _ hz => fun he => (hz he).elim,k.isOpen_compl,e⟩
  obtain ⟨U,V,ou,ov,ku,kv,sub⟩ := generalized_tube_lemma hk hk op
    (fun _ h => fun e => hi h.1 h.2 e)
  exact ⟨_,ou.inter ov,subset_inter ku kv,fun x hx y hy e =>
    sub (a:=(x,y)) ⟨hx.1,hy.2⟩ e⟩

theorem image_open_in_interior {i : A → X} (hi : IsEmbedding i) {U : Set A}
    (op : IsOpen U) (sub : i '' U ⊆ interior (range i)) : IsOpen (i '' U) := by
  obtain ⟨V,hv,eq⟩ := hi.isInducing.isOpen_iff.mp op
  have e : i '' U = V ∩ interior (range i) := by
    rw [← eq] at sub ⊢
    rw [image_preimage_eq_inter_range] at sub ⊢
    exact subset_antisymm (subset_inter inter_subset_left sub)
      (inter_subset_inter_right V interior_subset)
  rw [e]
  exact hv.inter isOpen_interior

/-- A compact piece with two embeddings gives a common open chart around
points which are interior for both embeddings. -/
theorem transfer_open
    {i : A → X} {p : A → Y} (hi : IsEmbedding i) (hp : IsEmbedding p)
    (u : S → A) (left : ∀ z, i (u z) ∈ interior (range i))
    (right : ∀ z, p (u z) ∈ interior (range p)) :
    ∃ W : Set Y, IsOpen W ∧ ∃ k : ↥W → X, IsOpenEmbedding k ∧
      ∀ z : S, ∃ h : p (u z) ∈ W, k ⟨_,h⟩ = i (u z) := by
  let D := i ⁻¹' interior (range i) ∩ p ⁻¹' interior (range p)
  have od : IsOpen D := (isOpen_interior.preimage hi.continuous).inter
    (isOpen_interior.preimage hp.continuous)
  have ip : IsOpenEmbedding (D.domRestrict p) := by
    refine ⟨hp.comp .subtypeVal,?_⟩
    rw [Set.range_restrict]
    exact image_open_in_interior hp od (by rintro _ ⟨a,ha,rfl⟩; exact ha.2)
  have ii : IsOpenEmbedding (D.domRestrict i) := by
    refine ⟨hi.comp .subtypeVal,?_⟩
    rw [Set.range_restrict]
    exact image_open_in_interior hi od (by rintro _ ⟨a,ha,rfl⟩; exact ha.1)
  let e := ip.isEmbedding.toHomeomorph
  refine ⟨_,ip.isOpen_range,_,ii.comp e.symm.isOpenEmbedding,?_⟩
  intro z
  let a : ↥D := ⟨u z,left z,right z⟩
  exact ⟨⟨a,rfl⟩,congrArg (D.domRestrict i) (e.symm_apply_apply a)⟩

theorem local_prod {p : S → X} {q : T → Y}
    (hp : IsLocalHomeomorph p) (hq : IsLocalHomeomorph q) :
    IsLocalHomeomorph (Prod.map p q) := by
  rintro ⟨s,t⟩
  obtain ⟨e,h,rfl⟩ := hp s
  obtain ⟨f,k,rfl⟩ := hq t
  exact ⟨e.prod f,⟨h,k⟩,rfl⟩

theorem bicollar_of_graph [CompactSpace S] [T2Space Y]
    (f : C(S,X)) (p : S → Y) (hp : IsLocalHomeomorph p) (a : C(S,Cycle))
    {V : Set (Y × Cycle)} (ov : IsOpen V) (k : ↥V → X) (hk : IsOpenEmbedding k)
    (agree : ∀ z, ∃ h : (p z,a z) ∈ V, k ⟨_,h⟩ = f z) (inj : Function.Injective f) :
    HasBicollar f := by
  let e : S × Cycle ≃ₜ S × Cycle :=
    { toFun := fun z => (z.1,a z.1+z.2)
      invFun := fun z => (z.1,z.2-a z.1)
      left_inv := by rintro ⟨x,t⟩; simp
      right_inv := by rintro ⟨x,t⟩; simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let F : S × ℝ → Y × Cycle := fun z => (p z.1,a z.1 + ang z.2)
  have loc : IsLocalHomeomorph F :=
    (local_prod hp (Homeomorph.refl Cycle).isLocalHomeomorph).comp
      (e.isLocalHomeomorph.comp (local_prod (Homeomorph.refl S).isLocalHomeomorph
      (AddCircle.isCoveringMap_coe (1:ℝ)).isLocalHomeomorph))
  have zero (x : S) : F (x,0) = (p x,a x) := by simp [F,ang]
  have mem (x : S) : F (x,0) ∈ V := by rw [zero]; exact (agree x).choose
  have gi : InjOn F (univ ×ˢ ({0} : Set ℝ)) := by
    rintro ⟨x,t⟩ ⟨_,(ht : t = 0)⟩ ⟨y,s⟩ ⟨_,(hs : s = 0)⟩ hh
    subst t; subst s
    rw [zero,zero] at hh
    have H : f x = f y := (agree x).choose_spec.symm.trans
      ((congrArg k (Subtype.ext hh)).trans (agree y).choose_spec)
    exact Prod.ext (inj H) rfl
  obtain ⟨U,ou,su,ji⟩ := open_near_compact loc (isCompact_univ.prod isCompact_singleton) gi
  obtain ⟨_,R,_,or,all,zr,sub⟩ := generalized_tube_lemma (isCompact_univ (X:=S))
      (isCompact_singleton (x:=(0:ℝ))) (ou.inter (ov.preimage loc.continuous))
      (by rintro ⟨x,t⟩ h; have he : t = 0 := h.2; subst t; exact ⟨su h,mem x⟩)
  let b : S × ↥R → S × ℝ := Prod.map id Subtype.val
  have hb : IsOpenEmbedding b := IsOpenEmbedding.id.prodMap or.isOpenEmbedding_subtypeVal
  have h (x : S × ↥R) : b x ∈ U ∩ F ⁻¹' V := sub ⟨all (mem_univ _),x.2.property⟩
  let j : S × ↥R → ↥V := fun x => ⟨F (b x),(h x).2⟩
  have hj : IsOpenEmbedding j := by
    have gh : IsOpenEmbedding (Subtype.val ∘ j : S × ↥R → Y × Cycle) :=
      (loc.comp hb.isLocalHomeomorph).isOpenEmbedding_of_injective
        fun x y hxy => hb.injective (ji (h x).1 (h y).1 hxy)
    exact IsLocalHomeomorph.isOpenEmbedding_of_comp ov.isOpenEmbedding_subtypeVal.isLocalHomeomorph
      gh ((loc.continuous.comp hb.continuous).subtype_mk _)
  refine ⟨R,or,zr rfl,⟨_,(hk.comp hj).continuous⟩,hk.comp hj,fun x => ?_⟩
  exact (congrArg k (Subtype.ext (zero x))).trans (agree x).choose_spec
end SurfaceConcordance.GraphBuild

