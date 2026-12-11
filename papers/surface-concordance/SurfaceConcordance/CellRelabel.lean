import SurfaceConcordance.InsertPush
import SurfaceConcordance.InsertInclusion

/-! Transport of genuine double cosets, including the change of group
in the ordered and unordered loci. -/
noncomputable section
namespace SurfaceConcordance.Relabel
open CircleCount Sphere Set
variable {G K : Type*} [Group G] [Group K] {H : Subgroup G} {L : Subgroup K}
    (e : G ≃* K) (h : ∀ a, e a ∈ L ↔ a ∈ H)

include h in
def push : Label H → Label L :=
  Quotient.map' e (by
    intro a b hab
    obtain ⟨x,hx,y,hy,rfl⟩ := DoubleCoset.rel_iff.mp hab
    exact DoubleCoset.rel_iff.mpr
      ⟨e x,(h x).mpr hx,e y,(h y).mpr hy,by simp [mul_assoc]⟩)

def labels : Label H ≃ Label L where
  toFun := push e h
  invFun := push e.symm (fun a => by rw [← h,e.apply_symm_apply])
  left_inv := by
    intro D
    obtain ⟨a,rfl⟩ := Quotient.exists_rep D
    exact congrArg (label H) (e.symm_apply_apply a)
  right_inv := by
    intro D
    obtain ⟨a,rfl⟩ := Quotient.exists_rep D
    exact congrArg (label L) (e.apply_symm_apply a)

theorem invert (D : Label H) :
    labels e h (reverseLabel H D) = reverseLabel L (labels e h D) := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep D
  exact congrArg (label L) (map_inv e a)

def coordinates : Coordinate H ≃ Coordinate L :=
  (labels e h).subtypeEquiv (by
    intro D
    have one : labels e h (label H 1) = label L 1 := congrArg (label L) (map_one e)
    rw [← invert,← one,(labels e h).injective.eq_iff,(labels e h).injective.ne_iff])

def vector : ObstructionVector H →+ ObstructionVector L :=
  Finsupp.mapDomain.addMonoidHom (coordinates e h)

theorem transfer_map (x : G →₀ ZMod 2) :
    vector e h (transfer H x) = transfer L (Finsupp.mapDomain e x) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,Finsupp.mapDomain_add,ha,hb]
  | single a c =>
    rw [Finsupp.mapDomain_single,transfer,transfer,Finsupp.liftAddHom_apply_single,
      Finsupp.liftAddHom_apply_single,transferAt,transferAt]
    have law : (orderOf (e a) = 2 ∧ label L (e a) ≠ label L 1) ↔
        (orderOf a = 2 ∧ label H a ≠ label H 1) := by
      simp only [e.orderOf_eq,Ne,label_identity_iff,h]
    split
    · rename_i yes
      rw [dif_pos (law.mpr yes),Finsupp.singleAddHom_apply,Finsupp.singleAddHom_apply]
      exact Finsupp.mapDomain_single
    · rename_i no
      rw [dif_neg (mt law.mp no)]
      exact map_zero _

variable {M Q R : Type*} [TopologicalSpace M] [T2Space M] {A : M → Q} {C : M → R}
    (i : Inclusion A C) (d : OrderedDouble A → Label H) (r : OrderedDouble C → Label L)
    (same : ∀ p, r (i.pair p) = labels e h (d p))

include same in
theorem eligible (k : ConnectedComponents (UnorderedDouble A)) (c : Coordinate H) :
    (Nonempty (componentSet k ≃ₜ AddCircle (1 : ℝ)) ∧ IsConnected (orderedOver k) ∧
      ∀ z ∈ orderedOver k, d z = c.val) ↔
    (Nonempty (componentSet (i.component k) ≃ₜ AddCircle (1 : ℝ)) ∧
      IsConnected (orderedOver (i.component k)) ∧
      ∀ z ∈ orderedOver (i.component k), r z = (coordinates e h c).val) := by
  rw [← i.component_image, ← i.ordered_image]
  have homeo := i.unordered_embedding.isEmbedding.homeomorphImage (componentSet k)
  apply and_congr
  · exact ⟨fun ⟨f⟩ => ⟨homeo.symm.trans f⟩,fun ⟨f⟩ => ⟨homeo.trans f⟩⟩
  · rw [IsConnected, IsConnected, i.embedding.isInducing.isPreconnected_image, image_nonempty]
    have eq : (coordinates e h c).val = labels e h c.val := rfl
    simp only [forall_mem_image,same,eq,(labels e h).injective.eq_iff]

include same in
theorem count (surj : Function.Surjective i.pair) [Finite (Crossed A H d)] [Finite (Crossed C L r)] :
    vector e h (genericVector d) = genericVector r := by
  classical
  let j : Crossed A H d → Crossed C L r := fun k =>
    ⟨(i.component k.val.1,coordinates e h k.val.2),(eligible e h i d r same _ _).mp k.property⟩
  have bij : Function.Bijective j := by
    constructor
    · intro k l eq
      exact component_injective (i.component_inj (congrArg (fun c : Crossed C L r => c.val.1) eq))
    · intro c
      obtain ⟨p,hp⟩ := c.property.2.1.nonempty
      obtain ⟨q,rfl⟩ := surj p
      let k := ConnectedComponents.mk (forgetOrder q)
      have eq : i.component k = c.val.1 := hp
      obtain ⟨a,ha⟩ := (coordinates e h).surjective c.val.2
      refine ⟨⟨(k,a),(eligible e h i d r same k a).mpr ?_⟩,component_injective eq⟩
      rw [eq,ha]
      exact c.property
  let _ := Fintype.ofFinite (Crossed A H d)
  let _ := Fintype.ofFinite (Crossed C L r)
  unfold genericVector
  rw [map_sum]
  exact Fintype.sum_bijective j bij _ _ (fun _ => Finsupp.mapDomain_single)

end SurfaceConcordance.Relabel
