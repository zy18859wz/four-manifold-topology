import ParitySeed

/-! Passage of a clean slope through a binary splitting and the
positive cyclic meridian edge argument for the disk amalgam. -/
namespace EmbeddedSurfaces.SeamTransport
open TauCeti Alexander Amalgam MulAction
open scoped Pointwise
universe u v
local notation "Z" => Multiplicative ℤ
variable {G : Type*} [Group G]

/-- Every transporter of a mixed power with nonzero second exponent comes
from the peripheral lattice itself. -/
def Clean (a : Marking G) (h : G) (c : Commute a.meridian h) : Prop :=
  ∀ m n : ℤ, n ≠ 0 → ∀ g : G, g⁻¹ * (a.meridian^m * h^n) * g ∈ (Rim.oldEdge a h c).range →
    g ∈ (Rim.oldEdge a h c).range

theorem fixed_axis {G : Type*} [Group G] (T : GTree G) {m h : G}
    (hyp : T.IsHyperbolic h) (comm : Commute m h) (fixed : ∃ v : T.V, m • v = v) :
    m ∈ fixingSubgroup G (T.axis h) := by
  apply (mem_fixingSubgroup_iff G).mpr
  apply hyp.axis_subset (T.isConvex_fixedBy m) _ fixed
  intro v
  change m • h • v = h • v ↔ m • v = v
  rw [← mul_smul,comm.eq,mul_smul]
  exact (MulAction.injective h).eq_iff

theorem cyclic_edge_kernel (T : GTree G) (a : Marking G) {h : G} (hyp : T.IsHyperbolic h)
    (comm : Commute a.meridian h) (fixed : ∃ v : T.V, a.meridian • v = v)
    (cyclic : ∀ d : T.E, ∃ q : G, stabilizer G d = (Subgroup.zpowers a.meridian).map (MulAut.conj q).toMonoidHom) :
    fixingSubgroup G (T.axis h) = Subgroup.zpowers a.meridian := by
  have hm := fixed_axis T hyp comm fixed
  suffices hle : fixingSubgroup G (T.axis h) ≤ Subgroup.zpowers a.meridian from le_antisymm hle (Subgroup.zpowers_le.mpr hm)
  obtain ⟨v,hv⟩ := T.axis_nonempty h
  obtain ⟨c,_,hd,_,hr⟩ := hyp.exists_range_eq_axis hv
  have ne : c 0 ≠ c 1 := by intro he; have e := hd 0 1; rw [he,SerreGraph.dist_self] at e; contradiction
  obtain ⟨d,_,hle⟩ := T.exists_src_eq_and_stabilizer_inf_le ne
  have hfix : fixingSubgroup G (T.axis h) ≤ stabilizer G d := by
    intro g hg
    exact hle ⟨(mem_fixingSubgroup_iff G).mp hg _ (hr ▸ Set.mem_range_self _),
      (mem_fixingSubgroup_iff G).mp hg _ (hr ▸ Set.mem_range_self _)⟩
  obtain ⟨q,hq⟩ := cyclic d
  have hm' := hfix hm
  rw [hq,MonoidHom.map_zpowers] at hm'
  obtain ⟨n,hn⟩ := hm'
  change (MulAut.conj q a.meridian)^n = a.meridian at hn
  have hχ := congrArg a.character hn
  rw [map_zpow,MulAut.conj_apply,map_mul,map_mul,map_inv,a.positive] at hχ
  have hn' : n = 1 := by simpa [mul_comm] using congrArg Multiplicative.toAdd hχ
  rw [hn',zpow_one] at hn
  rwa [hq,MonoidHom.map_zpowers,show (MulAut.conj q).toMonoidHom a.meridian = _ from hn] at hfix

theorem root_from_meridian_centralizer (T : GTree G) (a : Marking G) (h : G)
    (ker : fixingSubgroup G (T.axis h) = Subgroup.zpowers a.meridian)
    (tf : ∀ g : G, g ^ 2 = 1 → g = 1)
    (primitive : ∀ g : G, Commute g a.meridian → ∀ n : ℤ, g^n = h → n = 1 ∨ n = -1) :
    FreeBoundary.RootFree h := by
  intro g n he
  have gc : Commute g h := he ▸ Commute.self_zpow g n
  have hst : g ∈ stabilizer G (T.axis h) := mem_stabilizer_iff.mpr (by rw [T.smul_axis,gc.eq,mul_inv_cancel_right])
  exact primitive g (Subgroup.mem_centralizer_singleton_iff.mp ((LineStabilizer.reflection_exclusion _ _ _ a.positive ker tf).1 hst)) n he

/-- An element of an elliptic vertex subgroup fixing no edge cannot be
transported back into that vertex by an element outside it. -/
theorem transporter_at_vertex (T : GTree G) (v : T.V) {x q : G}
    (hx : x ∈ stabilizer G v) (hy : q⁻¹*x*q ∈ stabilizer G v)
    (none : ∀ d : T.E, x ∉ stabilizer G d) : q ∈ stabilizer G v := by
  change q • v = v
  by_contra hn
  obtain ⟨e,_,hle⟩ := T.exists_src_eq_and_stabilizer_inf_le hn
  apply none e
  apply hle
  refine ⟨?_,hx⟩
  have he := congrArg (q • ·) (mem_stabilizer_iff.mp hy)
  change x • (q • v) = q • v
  simpa only [mul_smul,smul_inv_smul] using he

/-- Old transporters persist if none of the old mixed powers is conjugate
into the gluing edge. The comparison uses the actual split retraction. -/
theorem clean_old_vertex {B : Type u} {A : Type u} {D : Type v} [Group A] [Group B] [Group D]
    (l : D →* A) (j : D →* B) (hl : Function.Injective l) (hj : Function.Injective j)
    (r : GroupPushout l j →* A) (retract : Function.LeftInverse r (left l j))
    (a : Marking A) (b : Marking (GroupPushout l j)) (mark : b.meridian = left l j a.meridian)
    (h : A) (c : Commute a.meridian h) (c' : Commute b.meridian (left l j h))
    (clean : Clean a h c)
    (none : ∀ m n : ℤ, n ≠ 0 → ∀ q : A, MulAut.conj q (a.meridian^m*h^n) ∉ l.range) :
    Clean b (left l j h) c' := by
  let T := Segment.tree l j hl hj
  let i := left l j
  let v := T.src (Segment.baseDart l j hl hj)
  have hs : stabilizer _ v = i.range := Segment.source_stabilizer ..
  have inc (p : Z×Z) : Rim.oldEdge b (i h) c' p = i (Rim.oldEdge a h c p) := by
    change b.meridian^p.1.toAdd * i h ^ p.2.toAdd = i (a.meridian ^ p.1.toAdd * h ^ p.2.toAdd)
    rw [mark,map_mul,map_zpow,map_zpow]
  intro m n hn q hq
  obtain ⟨z,hz⟩ := hq
  rw [inc] at hz
  have eqn : b.meridian^m*(i h)^n = i (a.meridian^m*h^n) := by rw [mark,map_mul,map_zpow,map_zpow]
  rw [eqn] at hz
  obtain ⟨u,rfl⟩ : q ∈ i.range := by
    rw [← hs]
    apply transporter_at_vertex T v (x := i (a.meridian^m*h^n))
    · rw [hs]; exact ⟨_,rfl⟩
    · rw [hs]; exact ⟨_,hz⟩
    · intro e he
      obtain ⟨g,hg⟩ := Segment.dart_stabilizer l j hl hj e
      obtain ⟨_,⟨t,rfl⟩,ht⟩ := hg ▸ he
      change MulAut.conj g (i (l t)) = i (a.meridian^m*h^n) at ht
      have hh := congrArg r ht
      rw [MulAut.conj_apply,map_mul,map_mul,map_inv,show r (i (l t)) = l t from retract _,
        show r (i (a.meridian^m*h^n)) = _ from retract _] at hh
      apply none m n hn (r g)⁻¹
      exact ⟨t,by simp [← hh,mul_assoc]⟩
  have he : Rim.oldEdge a h c z = u⁻¹*(a.meridian^m*h^n)*u :=
    retract.injective (by simpa only [map_inv,map_mul] using hz)
  obtain ⟨p,hp⟩ := clean m n hn u ⟨z,he⟩
  exact ⟨p,(inc p).trans (congrArg i hp)⟩

end EmbeddedSurfaces.SeamTransport
