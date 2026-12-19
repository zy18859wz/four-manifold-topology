module

public import Formal.Orientation
public import Cover

@[expose] public section
noncomputable section
namespace Niu

/-- The subgroup of inner automorphisms of a group. -/
def inner (G : Type) [Group G] : Subgroup (MulAut G) := (MulAut.conj (G := G)).range

instance innerNormal (G : Type) [Group G] : (inner G).Normal where
  conj_mem := by
    rintro _ ⟨x,rfl⟩ a
    refine ⟨a x, ?_⟩
    ext y
    change a x * y * (a x)⁻¹ = a (x * a.symm y * x⁻¹)
    rw [map_mul, map_mul, map_inv, a.apply_symm_apply]

abbrev Outer (G : Type) [Group G] := (MulAut G) ⧸ inner G

/-- A universal covering with deck group presented on the left. -/
structure Deck (G M X : Type) [Group G] [TopologicalSpace M] [TopologicalSpace X] where
  p : X → M
  ρ : G →* (X ≃ₜ X)
  cov : IsCoveringMap p
  onto : Function.Surjective p
  universal : SimplyConnectedSpace X
  localPath : LocallyPathConnectedSpace X
  fiber : ∀ x y, p x = p y ↔ ∃ g, ρ g x = y
  free : ∀ g x, ρ g x = x → g = 1
  hausdorff : T2Space M

namespace Deck
variable {G M X : Type} [Group G] [TopologicalSpace M] [TopologicalSpace X]
  (d : Deck G M X)

@[fun_prop] theorem continuous_p : Continuous d.p := d.cov.continuous

@[simp] theorem project (a : G) (x : X) : d.p (d.ρ a x) = d.p x :=
  ((d.fiber _ _).mpr ⟨a,rfl⟩).symm

theorem orbit_inj (x : X) : Function.Injective (fun a => d.ρ a x) := by
  intro a b e
  apply inv_mul_eq_one.mp
  apply d.free _ x
  change d.ρ a x = d.ρ b x at e
  rw [map_mul, map_inv, Homeomorph.mul_apply, ← e, Homeomorph.inv_apply,
    Homeomorph.symm_apply_apply]

/-- Near a fixed pair, at most one group element can carry the first point
to the second. For points in the same fiber, translate one sheet into the other. -/
theorem local_transporter [T2Space M] (z : X × X) :
    ∃ U : Set (X × X), z ∈ U ∧ IsOpen U ∧
      ∃ g : G, ∀ u ∈ U, ∀ h : G, d.ρ h u.1 = u.2 → h = g := by
  by_cases hz : d.p z.1 = d.p z.2
  · obtain ⟨g,hg⟩ := (d.fiber _ _).mp hz
    let V := (d.cov.isLocalHomeomorph.localInverseAt z.2).target
    have hv : z.2 ∈ V := d.cov.isLocalHomeomorph.self_mem_localInverseAt_target
    have ho : IsOpen V := (d.cov.isLocalHomeomorph.localInverseAt z.2).open_target
    refine ⟨(d.ρ g ⁻¹' V) ×ˢ V, ⟨?_,hv⟩, (ho.preimage (d.ρ g).continuous).prod ho, g, ?_⟩
    · exact (Set.mem_preimage.mpr (hg.symm ▸ hv))
    · intro u hu h he
      apply d.orbit_inj u.1
      apply d.cov.isLocalHomeomorph.injOn_localInverseAt_target (x := z.2) _ hu.1
      · exact (d.project h u.1).trans (d.project g u.1).symm
      · change d.ρ h u.1 ∈ V
        rw [he]
        exact hu.2
  · refine ⟨{u : X × X | d.p u.1 = d.p u.2}ᶜ, hz, ?_, 1, ?_⟩
    · exact (isClosed_eq (d.continuous_p.comp continuous_fst)
        (d.continuous_p.comp continuous_snd)).isOpen_compl
    · intro u hu h he
      exact (hu ((d.fiber _ _).mpr ⟨h,he⟩)).elim

/-- Proper discontinuity in the compact-transporter form, from the covering,
orbit criterion and freeness, with no metric or compactness of the base. -/
theorem proper_of_hausdorff [T2Space M] (K C : Set X) (hK : IsCompact K) (hC : IsCompact C) :
    {g : G | ∃ x ∈ K, d.ρ g x ∈ C}.Finite := by
  choose U hu ho g hg using d.local_transporter
  obtain ⟨L,hL⟩ := (hK.prod hC).elim_finite_subcover U ho
    (fun z _ => Set.mem_iUnion.mpr ⟨z,hu z⟩)
  apply (L.finite_toSet.image g).subset
  rintro a ⟨x,hx,hax⟩
  obtain ⟨z,hz,he⟩ := Set.mem_iUnion₂.mp
    (hL (show (x,d.ρ a x) ∈ K ×ˢ C from ⟨hx,hax⟩))
  exact ⟨z,hz,(hg z _ he a rfl).symm⟩

theorem proper (K C : Set X) (hK : IsCompact K) (hC : IsCompact C) :
    {g : G | ∃ x ∈ K, d.ρ g x ∈ C}.Finite := by
  let : T2Space M := d.hausdorff
  exact d.proper_of_hausdorff K C hK hC

theorem faithful : Function.Injective d.ρ := by
  let := d.universal
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  exact fun _ _ h => d.orbit_inj x (congrArg (fun f : X ≃ₜ X => f x) h)

def Over (f : M ≃ₜ M) (F : X ≃ₜ X) : Prop := ∀ x, d.p (F x) = f (d.p x)

variable {d} {f g : M ≃ₜ M} {F K : X ≃ₜ X}

theorem Over.mul (h : d.Over f F) (k : d.Over g K) : d.Over (f * g) (F * K) := by
  intro x
  rw [Homeomorph.mul_apply, h, k, Homeomorph.mul_apply]

theorem Over.inv (h : d.Over f F) : d.Over f⁻¹ F⁻¹ := by
  intro x
  apply f.injective
  rw [← h, Homeomorph.inv_apply, Homeomorph.inv_apply, F.apply_symm_apply, f.apply_symm_apply]

variable (d)

theorem over_one : d.Over 1 1 := fun _ => rfl

theorem deck_over (a : G) : d.Over 1 (d.ρ a) := d.project a

theorem difference (h : d.Over f F) (k : d.Over f K) : ∃ a, F = d.ρ a * K := by
  let := d.universal
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨a, ha⟩ := (d.fiber (K x) (F x)).mp ((k x).trans (h x).symm)
  refine ⟨a, DFunLike.ext' (d.cov.eq_of_comp_eq F.continuous (d.ρ a * K).continuous ?_ x ha.symm)⟩
  funext y
  exact (h y).trans (((d.project a (K y)).trans (k y)).symm)

theorem inverse_pair {u v : X → X} (hu : Continuous u) (hv : Continuous v)
    (hp : ∀ x, d.p (u x) = f (d.p x)) (hq : ∀ x, d.p (v x) = f.symm (d.p x))
    (x₀ : X) (hx : v (u x₀) = x₀) : Function.LeftInverse v u := by
  let := d.universal
  have e : (v ∘ u) = id := by
    apply d.cov.eq_of_comp_eq (hv.comp hu) continuous_id _ x₀ hx
    funext x
    simp only [Function.comp_apply, hq, hp, f.symm_apply_apply, id_eq]
  exact fun x => congrFun e x

theorem lift_exists (f : M ≃ₜ M) : ∃ F, d.Over f F := by
  let := d.universal
  let := d.localPath
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨y, hy⟩ := d.onto (f (d.p x))
  obtain ⟨u, ⟨ux, hu⟩, _⟩ := d.cov.existsUnique_continuousMap_lifts
    ⟨fun x => f (d.p x), f.continuous.comp d.continuous_p⟩ x y hy
  obtain ⟨v, ⟨vy, hv⟩, _⟩ := d.cov.existsUnique_continuousMap_lifts
    ⟨fun y => f.symm (d.p y), f.symm.continuous.comp d.continuous_p⟩ y x
    (by change d.p x = f.symm (d.p y); rw [hy, f.symm_apply_apply])
  have a : ∀ z, d.p (u z) = f (d.p z) := congrFun hu
  have b : ∀ z, d.p (v z) = f.symm (d.p z) := congrFun hv
  have l := d.inverse_pair (f := f) u.continuous v.continuous a b x (by rw [ux,vy])
  have r := d.inverse_pair (f := f.symm) v.continuous u.continuous b a y (by rw [vy,ux])
  exact ⟨⟨⟨u, v, l, r⟩, u.continuous, v.continuous⟩, a⟩

theorem conjugate (h : d.Over f F) (g : G) : ∃ b, d.ρ b = F * d.ρ g * F⁻¹ := by
  have H : d.Over 1 (F * d.ρ g * F⁻¹) := by
    simpa only [mul_one, mul_inv_cancel] using (h.mul (d.deck_over g)).mul h.inv
  obtain ⟨b, hb⟩ := d.difference H d.over_one
  exact ⟨b, by rw [hb, mul_one]⟩

def twist (h : d.Over f F) : MulAut G where
  toFun a := (d.conjugate h a).choose
  invFun a := (d.conjugate h.inv a).choose
  left_inv a := by
    apply d.faithful
    rw [(d.conjugate h.inv _).choose_spec, (d.conjugate h _).choose_spec]
    group
  right_inv a := by
    apply d.faithful
    rw [(d.conjugate h _).choose_spec, (d.conjugate h.inv _).choose_spec]
    group
  map_mul' a b := by
    apply d.faithful
    rw [(d.conjugate h _).choose_spec, map_mul, map_mul,
      (d.conjugate h _).choose_spec, (d.conjugate h _).choose_spec]
    group

theorem twist_eq (h : d.Over f F) (a : G) :
    d.ρ (d.twist h a) = F * d.ρ a * F⁻¹ := (d.conjugate h a).choose_spec

theorem twist_mul (h : d.Over f F) (k : d.Over g K) :
    d.twist (h.mul k) = d.twist h * d.twist k := by
  ext a
  apply d.faithful
  rw [MulAut.mul_apply, d.twist_eq, d.twist_eq, d.twist_eq]
  group

theorem twist_change (h : d.Over f F) (k : d.Over f K) (a : G) (ha : F = d.ρ a * K) :
    d.twist h = MulAut.conj a * d.twist k := by
  ext x
  apply d.faithful
  rw [d.twist_eq, MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, map_mul,
    d.twist_eq, ha]
  group

def action (f : M ≃ₜ M) : Outer G :=
  (QuotientGroup.mk' (inner G)) (d.twist (d.lift_exists f).choose_spec)

theorem action_eq (h : d.Over f F) : d.action f = QuotientGroup.mk' (inner G) (d.twist h) := by
  obtain ⟨a, ha⟩ := d.difference (d.lift_exists f).choose_spec h
  have he : QuotientGroup.mk' (inner G) (MulAut.conj a) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨a,rfl⟩
  rw [action, d.twist_change _ h a ha, map_mul, he, one_mul]

def outer : (M ≃ₜ M) →* Outer G :=
  MonoidHom.mk' d.action (by
    intro f g
    have hf := (d.lift_exists f).choose_spec
    have hg := (d.lift_exists g).choose_spec
    rw [d.action_eq (hf.mul hg), d.twist_mul, map_mul, d.action_eq hf, d.action_eq hg])

theorem outer_eq (h : d.Over f F) : d.outer f = QuotientGroup.mk' (inner G) (d.twist h) :=
  d.action_eq h

def Central (F : X ≃ₜ X) : Prop := ∀ a, F * d.ρ a = d.ρ a * F

theorem central_iff (F : X ≃ₜ X) : d.Central F ↔ ∀ a x, F (d.ρ a x) = d.ρ a (F x) :=
  ⟨fun h a x => DFunLike.congr_fun (h a) x, fun h a => Homeomorph.ext (h a)⟩

theorem ker_iff (f : M ≃ₜ M) : d.outer f = 1 ↔ ∃ F, d.Over f F ∧ d.Central F := by
  constructor
  · intro e
    obtain ⟨F, h⟩ := d.lift_exists f
    rw [d.outer_eq h, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at e
    obtain ⟨a, ha⟩ := e
    refine ⟨(d.ρ a)⁻¹ * F, by simpa only [inv_one, one_mul] using (d.deck_over a).inv.mul h, ?_⟩
    intro b
    have hb := d.twist_eq h b
    rw [← ha, MulAut.conj_apply, map_mul, map_inv, map_mul] at hb
    calc
      _ = (d.ρ a)⁻¹ * (F * d.ρ b * F⁻¹) * F := by group
      _ = _ := by rw [← hb]; group
  · rintro ⟨F, h, hc⟩
    have e : d.twist h = 1 := by
      ext a
      apply d.faithful
      rw [d.twist_eq, hc, mul_inv_cancel_right]
      rfl
    rw [d.outer_eq h, e, map_one]

theorem central_unique (hz : Subgroup.center G = ⊥) (h : d.Over f F) (hc : d.Central F)
    (k : d.Over f K) (kc : d.Central K) : F = K := by
  obtain ⟨a, ha⟩ := d.difference h k
  have hmem : a ∈ Subgroup.center G := by
    apply Subgroup.mem_center_iff.mpr
    intro b
    apply d.faithful
    rw [map_mul, map_mul]
    apply mul_right_cancel (b := K)
    have hb := hc b
    rw [ha, mul_assoc, kc] at hb
    simpa only [mul_assoc] using hb.symm
  rw [hz, Subgroup.mem_bot] at hmem
  rw [ha, hmem, map_one, one_mul]

def canonical (hz : Subgroup.center G = ⊥) : ↥d.outer.ker →* (X ≃ₜ X) :=
  MonoidHom.mk' (fun f => ((d.ker_iff f.val).mp f.property).choose) (by
    intro a b
    have ha := ((d.ker_iff a.val).mp a.property).choose_spec
    have hb := ((d.ker_iff b.val).mp b.property).choose_spec
    have hc := ((d.ker_iff (a*b).val).mp (a*b).property).choose_spec
    refine d.central_unique hz hc.1 hc.2 (ha.1.mul hb.1) ?_
    intro g
    rw [mul_assoc, hb.2, ← mul_assoc, ha.2, mul_assoc])

theorem canonical_over (hz : Subgroup.center G = ⊥) (a : ↥d.outer.ker) :
    d.Over a.val (d.canonical hz a) :=
  ((d.ker_iff a.val).mp a.property).choose_spec.1

theorem canonical_central (hz : Subgroup.center G = ⊥) (a : ↥d.outer.ker) :
    d.Central (d.canonical hz a) :=
  ((d.ker_iff a.val).mp a.property).choose_spec.2

end Deck
end Niu
