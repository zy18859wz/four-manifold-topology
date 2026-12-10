import VerticalAxis

/-! Proper roots of the distinguished curves in the actual seed groups. -/
namespace EmbeddedSurfaces.VerticalSeed
open Alexander Amalgam DoubleEmbedding SurgerySpan RecognizedTower TauCeti
open scoped Pointwise
universe u v
local notation "Z" => Multiplicative ℤ
variable {U : Type v} [Group U] {a k : MarkedGroup.{u}} (f : Horizontal U a)
  (C : Subgroup U) (γ : Z ≃* C) (kn : KnotDatum k)

theorem even_root (x y : U) (hx : x ∉ C) (hy : y ∉ C)
    (ho : C ⊓ C.map (MulAut.conj x).toMonoidHom = ⊥)
    (primitive : ∀ g : a.carrier, Commute g a.mark.meridian → ∀ n : ℤ, g ^ n = f.ι (x*y) → n = 1 ∨ n = -1) :
    FreeBoundary.RootFree ((even f C γ kn).ι (left C.subtype C.subtype x * right C.subtype C.subtype y)) := by
  let T := tree (k := k) f C γ
  let H : amb (k := k) f C γ := (even f C γ kn).ι (left C.subtype C.subtype x * right C.subtype C.subtype y)
  let m := μ (k := k) f C γ
  let A := Rim.marking a.mark k.mark (h f C γ) (f.central _)
  let r := RimSurgery.collapse (l f C γ) k.mark.meridian kn.ab kn.positive
  have ker := even_axis_kernel f C γ kn x y hx hy ho
  have retractM : r m = a.mark.meridian := RimSurgery.collapse_old ..
  have retractH : r H = f.ι (x*y) := by
    change r ((even f C γ kn).ι _) = _
    rw [even_first_word,map_mul,map_mul,map_mul,map_inv]
    change _ * _ * _ * (r (lon f C γ kn))⁻¹ = _
    rw [show r (lon f C γ kn) = 1 from RimSurgery.collapse_longitude _ _ _ _ _ kn.nullHomology,
      inv_one,mul_one,mul_one,RimSurgery.collapse_old,RimSurgery.collapse_old,map_mul]
  change FreeBoundary.RootFree H
  intro g n hn
  have cg : Commute g H := by rw [← hn]; exact Commute.self_zpow g n
  have he : g • T.axis H = T.axis H := by
    rw [T.smul_axis,cg.eq,mul_inv_cancel_right]
  have hm : m ∈ fixingSubgroup (amb (k := k) f C γ) (T.axis H) := ker ▸ Subgroup.mem_zpowers m
  have cgm : (MulAut.conj g) m ∈ Subgroup.zpowers m := by
    rw [← (show fixingSubgroup _ (T.axis H) = _ from ker)]
    have hs := SubMulAction.fixingSubgroup_smul_eq_fixingSubgroup_map_conj (T.axis H) g
    rw [he] at hs
    rw [hs]
    exact ⟨m,hm,rfl⟩
  obtain ⟨j,hj⟩ := cgm
  change m ^ j = (MulAut.conj g) m at hj
  have hχ := congrArg A.character hj
  rw [map_zpow,MulAut.conj_apply,map_mul,map_mul,map_inv,show A.character m = _ from A.positive] at hχ
  have hj' : j = 1 := by simpa using congrArg Multiplicative.toAdd hχ
  have c : Commute m g := by
    rw [hj',zpow_one,MulAut.conj_apply] at hj
    exact (show m*g = g*m from by simpa only [mul_assoc,inv_mul_cancel,mul_one] using congrArg (· * g) hj)
  exact primitive (r g) (retractM ▸ c.symm.map r) n (by rw [← map_zpow,hn]; exact retractH)

theorem disk_primitive {I : Type v} [Nonempty I] {D : I → Type u} [∀ i, Group (D i)]
    (marks : ∀ i, Marking (D i)) (per : ∀ i, SeedDiskCentralizer.Peripheral (marks i))
    (x y : FreeGroup I) (count : FreeGroup I →* Z) (one : count (x*y) = Multiplicative.ofAdd 1) :
    ∀ g : SeedDiskCentralizer.Ambient marks, Commute g (SeedDiskCentralizer.μ marks) → ∀ n : ℤ,
      g ^ n = SeedDiskCentralizer.horizontal marks per (x*y) → n = 1 ∨ n = -1 := by
  intro g h n hn
  have hg := Subgroup.mem_centralizer_singleton_iff.mpr h
  rw [SeedDiskCentralizer.centralizer_eq marks per] at hg
  obtain ⟨⟨m,z⟩,rfl⟩ := hg
  let c := SeedDiskCentralizer.coordinates marks per
  have hb : c (1,x*y) = SeedDiskCentralizer.horizontal marks per (x*y) := by
    change Monoid.PushoutI.base (SeedDiskCentralizer.edge marks) 1 * _ = _; rw [map_one,one_mul]
  have he : (m,z)^n = ((1:Z),x*y) := SeedDiskCentralizer.coordinates_injective marks per
    ((c.map_zpow _ _).trans (hn.trans hb.symm))
  have he' := (count.map_zpow z n).symm.trans ((congrArg count (congrArg Prod.snd he)).trans one)
  have hz : (count z).toAdd * n = 1 := by simpa [mul_comm] using congrArg Multiplicative.toAdd he'
  exact Int.eq_one_or_neg_one_of_mul_eq_one (by simpa only [mul_comm n] using hz : n * (count z).toAdd = 1)

theorem length_two_root {A B : Type u} [Group A] [Group B] {D : Type v} [Group D]
    (l : D →* A) (j : D →* B) (hl : Function.Injective l) (hj : Function.Injective j)
    (g : GroupPushout l j) (hg : (Segment.tree l j hl hj).translationLength g = 2) : FreeBoundary.RootFree g := by
  let T := Segment.tree l j hl hj
  let d := GraphOfGroups.segment l j hl hj
  let : Group (GraphOfGroups.π₁ d false) := @GraphOfGroups.π₁.instGroup _ d false
  let π := GraphOfGroups.bassSerreProjection d false
  have hn (x : GroupPushout l j) : T.translationLength x ≠ 1 := by
    obtain ⟨v,hv⟩ := T.exists_dist_eq_translationLength x
    intro h
    obtain ⟨e,hs,ht⟩ := SerreGraph.exists_src_eq_and_tgt_eq_of_dist_eq_one (hv.trans h)
    have invariant : π.mapV (x • v : T.V) = π.mapV v :=
      GraphOfGroups.bassSerreProjection_mapV_smul ((Segment.pathEquiv l j hl hj).symm x) v
    have eqn : SerreGraph.segment.tgt (π.mapE e) = SerreGraph.segment.src (π.mapE e) :=
      (SerreGraph.Hom.map_tgt _ π e).trans (((congrArg π.mapV ht).trans invariant).trans ((congrArg π.mapV hs).symm.trans (π.map_src e).symm))
    exact Bool.not_ne_self _ eqn
  intro x n he
  rw [← he,GTree.translationLength_zpow] at hg
  change n.natAbs * T.translationLength x = 2 at hg
  have h0 : 0 < T.translationLength x := by by_contra! hz; rw [Nat.eq_zero_of_le_zero hz,mul_zero] at hg; contradiction
  have hm := hn x
  have h1 : n.natAbs ≠ 0 := by intro hz; rw [hz,zero_mul] at hg; contradiction
  have h2 : n.natAbs < 2 := by
    by_contra! hge
    have := Nat.mul_le_mul hge (show 2 ≤ T.translationLength x by omega)
    omega
  omega

theorem odd_root (W : Subgroup U) (η : Z ≃* W) {k₂ : MarkedGroup.{u}} (kn₂ : KnotDatum k₂) :
    FreeBoundary.RootFree (oddWord f C γ kn W η kn₂) :=
  length_two_root _ _ _ _ _ (odd_axis f C γ kn W η kn₂).1

end EmbeddedSurfaces.VerticalSeed
