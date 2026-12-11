import SurfaceConcordance.KleinQuotient

/-! Local interval bundle charts, common boundary and the two exceptional
orbits of the translation circle on the twisted interval bundle. -/
noncomputable section
namespace SurfaceConcordance.Klein
open Topology Set Band
set_option maxHeartbeats 500000

def lay (r : I) (p : Circle × Circle) : V := joint.q ((r,p.1),p.2)
theorem forget_lay (r p) : forget (lay r p) = mirror.q p := rfl

theorem lay_eq (r s : I) (p q : Circle × Circle) :
    lay r p = lay s q ↔
    (s = r ∧ q = p) ∨ (s = reflect.d r ∧ q = mirror.turn p) := by
  rw [lay,lay,joint.eq]
  rcases p with ⟨x,y⟩
  rcases q with ⟨z,w⟩
  simp only [Flip.turn,joint,Prod.mk.injEq,and_assoc]

theorem lay_sheet {O : Set (Circle × Circle)} (op : IsOpen O)
    (inj : Set.InjOn mirror.q O) :
    ∃ e : (I × O) ≃ₜ ↥(forget ⁻¹' (mirror.q '' O)),
      ∀ z, (e z).val = lay z.1 z.2.val := by
  let T := forget ⁻¹' (mirror.q '' O)
  let m (z : I × O) : V := lay z.1 z.2.val
  have hit (z) : m z ∈ T := ⟨z.2.val,z.2.property,rfl⟩
  let j : I × O → T := T.codRestrict m hit
  have ji : Function.Injective j := by
    intro x y h
    have h' : lay x.1 x.2.val = lay y.1 y.2.val := congrArg Subtype.val h
    have e := inj x.2.property y.2.property (congrArg forget h')
    rcases (lay_eq _ _ _ _).mp h' with u|u
    · exact Prod.ext u.1.symm (Subtype.ext e)
    · exact (mirror.free _ (e.trans u.2).symm).elim
  have js : Function.Surjective j := by
    rintro ⟨v,hv⟩
    obtain ⟨⟨⟨r,θ⟩,s⟩,rfl⟩ := joint.surj v
    obtain ⟨w,hw,e⟩ := hv
    rcases (mirror.eq w (θ,s)).mp e with h|h
    · exact ⟨(r,⟨w,hw⟩),Subtype.ext ((lay_eq r r w (θ,s)).mpr (.inl ⟨rfl,h⟩))⟩
    · exact ⟨(reflect.d r,⟨w,hw⟩),Subtype.ext ((lay_eq _ _ _ _).mpr
        (.inr ⟨(reflect.inv r).symm,h⟩))⟩
  have co : Continuous j := by
    apply Continuous.subtype_mk
    have h : Continuous (fun z : I × O => ((z.1,z.2.val.1),z.2.val.2)) := by fun_prop
    exact joint.continuous_q.comp h
  have mo : IsOpenMap m := joint.cov.isOpenMap.comp
    ((Homeomorph.prodAssoc I Circle Circle).symm.isOpenMap.comp
      (IsOpenMap.id.prodMap op.isOpenMap_subtype_val))
  exact ⟨(Equiv.ofBijective j ⟨ji,js⟩).toHomeomorphOfContinuousOpen co
    (mo.codRestrict hit),fun _ => rfl⟩

theorem local_trivialization (b : Bottle) :
    ∃ U : Set Bottle, IsOpen U ∧ b ∈ U ∧
      ∃ e : (I × U) ≃ₜ ↥(forget ⁻¹' U), ∀ z, forget (e z).val = z.2.val := by
  obtain ⟨p,rfl⟩ := mirror.surj b
  obtain ⟨O,op,mem,inj⟩ := mirror.cov.isLocalHomeomorph.isLocallyInjective p
  let U := mirror.q '' O
  let h : O ≃ₜ U :=
    (Equiv.Set.imageOfInjOn mirror.q O inj).toHomeomorphOfContinuousOpen
      (Continuous.subtype_mk (mirror.continuous_q.comp continuous_subtype_val) _)
      ((mirror.cov.isOpenMap.domRestrict op).codRestrict _)
  obtain ⟨e,he⟩ := lay_sheet op inj
  refine ⟨U,mirror.cov.isOpenMap _ op,⟨p,mem,rfl⟩,
    ((Homeomorph.refl I).prodCongr h.symm).trans e,?_⟩
  intro z
  change forget (e (z.1,h.symm z.2)).val = _
  rw [he,forget_lay]
  exact congrArg Subtype.val (h.apply_symm_apply z.2)

def advance (a : Circle) : C(V,V) :=
  joint.descend ⟨fun z => joint.q (z.1,z.2 + a),joint.continuous_q.comp (by fun_prop)⟩ (by
    rintro ⟨x,u⟩
    change joint.q (joint.d x,u+half+a) = joint.q (x,u+a)
    rw [add_right_comm]
    exact joint.q_turn (x,u+a))

theorem advance_zero (v : V) : advance 0 v = v := by
  obtain ⟨⟨x,s⟩,rfl⟩ := joint.surj v
  change joint.q (x,s+0) = joint.q (x,s)
  rw [add_zero]

theorem advance_sum (a b : Circle) (v : V) :
    advance (a+b) v = advance a (advance b v) := by
  obtain ⟨⟨x,s⟩,rfl⟩ := joint.surj v
  change joint.q (x,s+(a+b)) = joint.q (x,s+b+a)
  rw [add_comm a b,add_assoc]

theorem neg_fixed (x : Circle) : x = -x ↔ x = 0 ∨ x = half := by
  constructor
  · obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1:ℝ)) x
    intro h
    have he : ((y+y:ℝ):Circle) = 0 := by
      rw [AddCircle.coe_add]
      exact (eq_neg_iff_add_eq_zero.mp h)
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff _).mp he
    simp at hn
    rcases Int.even_or_odd' n with ⟨k,hk|hk⟩ <;> rw [hk] at hn <;> push_cast at hn
    · change (y:Circle) = 0 ∨ _
      left
      rw [show y=(k:ℝ) by linarith,int_zero]
    · change _ ∨ (y:Circle) = half
      right
      rw [show y = (k:ℝ)+1/2 by linarith,AddCircle.coe_add,int_zero,zero_add]
      rfl
  · rintro (rfl|rfl)
    · simp
    · exact eq_neg_iff_add_eq_zero.mpr half_add_half

theorem stabilizer (r : I) (θ s a : Circle) :
    advance a (lay r (θ,s)) = lay r (θ,s) ↔
      a = 0 ∨ (a = half ∧ (r:ℝ) = 1/2 ∧ (θ = 0 ∨ θ = half)) := by
  change joint.q ((r,θ),s+a) = joint.q ((r,θ),s) ↔ _
  have h : r = reflect.d r ↔ (r:ℝ) = 1/2 := by
    rw [Subtype.ext_iff]
    change (r:ℝ) = 1-(r:ℝ) ↔ _
    constructor <;> intro <;> linarith
  rw [eq_comm,joint.eq]
  change ((r,θ),s+a) = ((r,θ),s) ∨ ((r,θ),s+a) = ((reflect.d r,-θ),s+half) ↔ _
  simp only [Prod.mk.injEq, true_and,add_eq_left,add_right_inj,h,neg_fixed]
  tauto

end SurfaceConcordance.Klein

