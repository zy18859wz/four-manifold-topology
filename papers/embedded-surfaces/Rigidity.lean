import TauCeti.GroupTheory.GTree.Axis
import TauCeti.GroupTheory.GraphOfGroups.BassSerreTree
import EmbeddedSurfaces.Algebra.PeripheralEdges
import EmbeddedSurfaces.Algebra.FreeBoundary
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import EmbeddedSurfaces.Algebra.LineStabilizer
import EmbeddedSurfaces.Algebra.SurgeryDiagrams

/-! Axis criteria for the centralizers and transporters of nonmeridional
slopes in an action without inversion on an actual Serre tree. -/

namespace EmbeddedSurfaces.AxisRigidity
open TauCeti
open scoped Pointwise

variable {G : Type*} [Group G] (T : GTree G)

private theorem slope_translation {μ h : G} (hh : T.IsHyperbolic h)
    (hμ : μ ∈ fixingSubgroup G (T.axis h)) (a b : ℤ) (hb : b ≠ 0) :
    T.IsHyperbolic (μ ^ a * h ^ b) ∧ T.axis (μ ^ a * h ^ b) = T.axis h := by
  obtain ⟨v,hv⟩ := T.axis_nonempty h
  obtain ⟨c,_,hd,hs,hr⟩ := hh.exists_range_eq_axis hv
  have hn : b • (T.translationLength h : ℤ) ≠ 0 :=
    smul_ne_zero hb (by have := GTree.translationLength_pos_iff.mpr hh; omega)
  have ha := (mem_fixingSubgroup_iff G).mp ((fixingSubgroup G (T.axis h)).zpow_mem hμ a)
  have hm (n : ℤ) : (μ ^ a * h ^ b) • c n = c (n + b • (T.translationLength h : ℤ)) := by
    rw [mul_smul, zpow_smul_eq_add_zsmul hs, ha]
    rw [← hr]
    exact Set.mem_range_self _
  exact ⟨GTree.isHyperbolic_of_smul_eq_add hd hn hm,
    (GTree.axis_eq_range_of_smul_eq_add hd hn hm).trans hr⟩

/-- Multiplying a nonzero axial power by any pointwise-fixing meridian
power preserves its hyperbolic axis. -/
theorem mixed_hyperbolic {μ h : G} (hh : T.IsHyperbolic h)
    (hμ : μ ∈ fixingSubgroup G (T.axis h)) (a b : ℤ) (hb : b ≠ 0) :
    T.IsHyperbolic (μ ^ a * h ^ b) := (slope_translation T hh hμ a b hb).1

/-- The injective lattice parametrization has coordinates meridian first
and push-off second. -/
def lattice {μ h : G} (hc : Commute μ h) : Multiplicative ℤ × Multiplicative ℤ →* G :=
  (zpowersHom G μ).noncommCoprod (zpowersHom G h)
    (fun n k => (hc.zpow_left n.toAdd).zpow_right k.toAdd)

theorem lattice_injective {μ h : G} (hh : T.IsHyperbolic h) (hc : Commute μ h)
    (χ : G →* Multiplicative ℤ) (hp : χ μ = Multiplicative.ofAdd 1)
    (hμ : μ ∈ fixingSubgroup G (T.axis h)) : Function.Injective (lattice hc) := by
  apply (injective_iff_map_eq_one _).mpr
  rintro ⟨a,b⟩ hab
  change μ ^ a.toAdd * h ^ b.toAdd = 1 at hab
  have hb : b.toAdd = 0 := by
    by_contra hn
    have hhyp := (slope_translation T hh hμ a.toAdd b.toAdd hn).1
    rw [hab] at hhyp
    obtain ⟨v,_⟩ := T.axis_nonempty h
    exact GTree.isHyperbolic_iff.mp hhyp v (one_smul G v)
  have heq : μ ^ a.toAdd = 1 := by simpa [hb] using hab
  have hχ := congrArg χ heq
  rw [map_zpow, hp, χ.map_one] at hχ
  apply Prod.ext
  · exact Multiplicative.toAdd.injective (by simpa using congrArg Multiplicative.toAdd hχ)
  · exact Multiplicative.toAdd.injective hb

/-- Under alternative (i) of Lemma 6.5, the setwise axis stabilizer
consists exactly of the meridional lattice. -/
theorem stabilizer_eq_lattice {μ h : G} (hc : Commute μ h)
    (hfix : fixingSubgroup G (T.axis h) = Subgroup.zpowers μ)
    (htrans : ∀ g ∈ MulAction.stabilizer G (T.axis h), ∃ n : ℤ,
      ∀ v ∈ T.axis h, g • v = h ^ n • v) :
    MulAction.stabilizer G (T.axis h) = (lattice hc).range := by
  let S := MulAction.stabilizer G (T.axis h)
  have hμ : μ ∈ S := MulAction.fixingSubgroup_le_stabilizer G _ (hfix ▸ Subgroup.mem_zpowers μ)
  have hh : h ∈ S := by
    simp [S, MulAction.mem_stabilizer_iff, T.smul_axis]
  apply le_antisymm
  · intro g hg
    obtain ⟨n,hn⟩ := htrans g hg
    have hf : (h ^ n)⁻¹ * g ∈ fixingSubgroup G (T.axis h) := by
      apply (mem_fixingSubgroup_iff G).mpr
      intro v hv
      rw [mul_smul, hn v hv, inv_smul_smul]
    rw [hfix] at hf
    obtain ⟨m, hm⟩ := hf
    refine ⟨⟨Multiplicative.ofAdd m, Multiplicative.ofAdd n⟩, ?_⟩
    change μ ^ m * h ^ n = g
    change μ ^ m = _ at hm
    rw [((hc.zpow_left m).zpow_right n).eq, hm]
    group
  · rintro _ ⟨⟨a,b⟩,rfl⟩
    exact S.mul_mem (S.zpow_mem hμ a.toAdd) (S.zpow_mem hh b.toAdd)

/-- A nonmeridional slope on the axis has both transporter into the
stabilizer and centralizer equal to the lattice. The argument uses
translation of the characteristic set under conjugation. -/
theorem transporter_and_centralizer {μ h : G} (hh : T.IsHyperbolic h) (hc : Commute μ h)
    (hμ : μ ∈ fixingSubgroup G (T.axis h))
    (hs : MulAction.stabilizer G (T.axis h) = (lattice hc).range)
    (a b : ℤ) (hb : b ≠ 0) :
    let x := μ ^ a * h ^ b
    {g : G | g⁻¹ * x * g ∈ (lattice hc).range} = ((lattice hc).range : Set G) ∧
      Subgroup.centralizer {x} = (lattice hc).range := by
  let x := μ ^ a * h ^ b
  have hx := slope_translation T hh hμ a b hb
  have hxmem : x ∈ (lattice hc).range := ⟨⟨Multiplicative.ofAdd a,Multiplicative.ofAdd b⟩,rfl⟩
  have abel {u v} (hu : u ∈ (lattice hc).range) (hv : v ∈ (lattice hc).range) : Commute u v := by
    obtain ⟨u,rfl⟩ := hu
    obtain ⟨v,rfl⟩ := hv
    exact (Commute.all u v).map _
  have forwards {g : G} (hg : g⁻¹ * x * g ∈ (lattice hc).range) : g ∈ (lattice hc).range := by
    obtain ⟨⟨c,d⟩,he⟩ := hg
    change μ ^ c.toAdd * h ^ d.toAdd = g⁻¹ * x * g at he
    have ht : T.IsHyperbolic (g⁻¹ * x * g) := by
      simpa only [inv_inv, GTree.isHyperbolic_conj_iff] using
        (GTree.isHyperbolic_conj_iff (T := T) (h := g⁻¹)).mpr hx.1
    have hd : d.toAdd ≠ 0 := by
      intro hd
      rw [← he, hd, zpow_zero, mul_one] at ht
      obtain ⟨v,hv⟩ := T.axis_nonempty h
      exact GTree.isHyperbolic_iff.mp ht v
        ((mem_fixingSubgroup_iff G).mp ((fixingSubgroup G (T.axis h)).zpow_mem hμ _) v hv)
    have he' := (slope_translation T hh hμ c.toAdd d.toAdd hd).2
    rw [he] at he'
    apply (lattice hc).range.inv_mem_iff.mp
    rw [← hs, MulAction.mem_stabilizer_iff, ← hx.2, T.smul_axis, inv_inv, hx.2]
    exact he'
  have commute_mem {g : G} (hg : g ∈ (lattice hc).range) : g⁻¹ * x * g = x := by
    rw [mul_assoc, ← (abel hg hxmem).eq, inv_mul_cancel_left]
  constructor
  · ext g
    change (g⁻¹ * x * g ∈ (lattice hc).range) ↔ _
    exact ⟨forwards, fun hg => (commute_mem hg).symm ▸ hxmem⟩
  · ext g
    constructor
    · intro hg
      apply forwards
      have he := Subgroup.mem_centralizer_singleton_iff.mp hg
      rw [mul_assoc, ← he, inv_mul_cancel_left]
      exact hxmem
    · exact fun hg => Subgroup.mem_centralizer_singleton_iff.mpr (abel hg hxmem).eq


private theorem translations {μ h : G} {c : ℤ → T.V}
    (hc : ∀ m n, T.dist (c m) (c n) = (m - n).natAbs)
    (hr : Set.range c = T.axis h) (χ : G →* Multiplicative ℤ)
    (hp : χ μ = Multiplicative.ofAdd 1)
    (hfix : fixingSubgroup G (T.axis h) = Subgroup.zpowers μ)
    (htf : ∀ x : G, x ^ 2 = 1 → x = 1)
    (g : MulAction.stabilizer G (T.axis h)) :
    ∃ t : ℤ, ∀ n : ℤ, (g : G) • c n = c (n + t) := by
  have hsg := MulAction.mem_stabilizer_iff.mp g.property
  have hsg' : (g : G) • Set.range c = Set.range c :=
    (congrArg ((g : G) • ·) hr).trans (hsg.trans hr.symm)
  have tex (n : ℤ) : (g : G) • c n ∈ Set.range c := by
    exact hsg' ▸ (show (g : G) • c n ∈ (g : G) • Set.range c from ⟨c n,Set.mem_range_self n,rfl⟩)
  choose f hf using tex
  have hi (m n : ℤ) : (f m - f n).natAbs = (m - n).natAbs := by
    rw [← hc, hf, hf, T.dist_smul, hc]
  have h10 := hi 1 0
  rcases (show f 1 - f 0 = 1 ∨ f 1 - f 0 = -1 by omega) with h | h
  · refine ⟨f 0,fun n => (hf n).symm.trans (congrArg c ?_)⟩
    have := hi n 0
    have := hi n 1
    omega
  · have hinj : Function.Injective c := by
      intro a b hab
      have := hc a b
      rw [hab, TauCeti.SerreGraph.dist_self] at this
      omega
    apply False.elim
    apply LineStabilizer.no_integer_line_reflection c hinj μ χ hp (hr ▸ hfix) htf g (f 0)
    intro n
    apply (hf n).symm.trans (congrArg c ?_)
    have := hi n 0
    have := hi n 1
    omega

/-- A root-free null-homologous hyperbolic element generates the translation
image. The proof identifies the character-zero subgroup of the stabilizer
with its subgroup of integral translations; a generator of the former is
therefore a candidate root in the original group. -/
theorem powers_on_axis_of_rootFree {μ h : G} (hh : T.IsHyperbolic h)
    (χ : G →* Multiplicative ℤ) (hp : χ μ = Multiplicative.ofAdd 1)
    (hfix : fixingSubgroup G (T.axis h) = Subgroup.zpowers μ)
    (htf : ∀ x : G, x ^ 2 = 1 → x = 1)
    (hz : χ h = 1) (hroot : FreeBoundary.RootFree h) :
    ∀ g ∈ MulAction.stabilizer G (T.axis h), ∃ n : ℤ,
      ∀ v ∈ T.axis h, g • v = h ^ n • v := by
  classical
  let S := MulAction.stabilizer G (T.axis h)
  obtain ⟨v,hv⟩ := T.axis_nonempty h
  obtain ⟨c,_,hd,_,hr⟩ := hh.exists_range_eq_axis hv
  have hinj : Function.Injective c := by
    intro a b hab
    have := hd a b
    rw [hab, TauCeti.SerreGraph.dist_self] at this
    omega
  choose t ht using translations T hd hr χ hp hfix htf
  let τ : S →* Multiplicative ℤ :=
    { toFun := fun g => Multiplicative.ofAdd (t g)
      map_one' := by
        have he := ht 1 0
        change (1 : G) • c 0 = _ at he
        have hv := hinj (by simpa using he : c 0 = c (t 1))
        exact Multiplicative.toAdd.injective hv.symm
      map_mul' := by
        intro g k
        have he := ht (g * k) 0
        change ((g : G) * (k : G)) • c 0 = _ at he
        rw [mul_smul, ht, ht] at he
        apply Multiplicative.toAdd.injective
        change t (g*k) = t g + t k
        have := hinj he
        omega }
  have hμ : μ ∈ S := MulAction.fixingSubgroup_le_stabilizer G _ (hfix ▸ Subgroup.mem_zpowers μ)
  let M : S := ⟨μ,hμ⟩
  have hk : τ.ker = Subgroup.zpowers M := by
    ext a
    have hf : (a : G) ∈ fixingSubgroup G (T.axis h) ↔ t a = 0 := by
      constructor
      · intro ha
        have hv0 : c 0 ∈ T.axis h := hr ▸ Set.mem_range_self 0
        have he := ht a 0
        rw [(mem_fixingSubgroup_iff G).mp ha _ hv0, zero_add] at he
        exact (hinj he).symm
      · intro ha
        apply (mem_fixingSubgroup_iff G).mpr
        rw [← hr]
        rintro _ ⟨n,rfl⟩
        simp [ht,ha]
    change t a = 0 ↔ _
    rw [← hf, hfix]
    exact ⟨fun ⟨n,hn⟩ => ⟨n, Subtype.ext hn⟩, fun ⟨n,hn⟩ => ⟨n,congrArg Subtype.val hn⟩⟩
  let φ := χ.comp S.subtype
  let e := PrimitiveKernel.rangeEquiv τ φ M hk hp
  obtain ⟨u,hu⟩ := e.isCyclic.mpr (inferInstance : IsCyclic τ.range)
  have hs : h ∈ S := by simp [S, MulAction.mem_stabilizer_iff, T.smul_axis]
  let H : φ.ker := ⟨⟨h,hs⟩,hz⟩
  obtain ⟨k,hk'⟩ := hu H
  have hkG : (u.val.val : G) ^ k = h := congrArg (fun a : φ.ker => a.val.val) hk'
  have hgen : u = H ∨ u = H⁻¹ := by
    rcases hroot _ _ hkG with rfl | rfl
    · exact Or.inl (by simpa using hk')
    · exact Or.inr (by simpa using congrArg Inv.inv hk')
  intro g hg
  let a : S := ⟨g,hg⟩
  obtain ⟨y,hy⟩ := e.surjective (τ.rangeRestrict a)
  have he : τ y.val = τ a := congrArg Subtype.val hy
  obtain ⟨n,hn⟩ := hu y
  have hyH : ∃ j : ℤ, y = H ^ j := by
    rcases hgen with rfl | hgen
    · exact ⟨n,hn.symm⟩
    · exact ⟨-n, by simpa [hgen] using hn.symm⟩
  obtain ⟨j,rfl⟩ := hyH
  have hval : t ((H ^ j).val) = t a := congrArg Multiplicative.toAdd he
  refine ⟨j,?_⟩
  rw [← hr]
  rintro _ ⟨n,rfl⟩
  have endeq := (ht ((H ^ j).val) n).symm
  rw [hval] at endeq
  exact (ht a n).trans (by simpa only [Subgroup.coe_zpow] using endeq)

/-- Lemma 6.5. Either hypothesis on the axial translation suffices. Only
absence of two-torsion and a positive integral character are needed from
the paper's torsion and homology assumptions. -/
theorem axis_criterion {μ h : G} (hh : T.IsHyperbolic h)
    (χ : G →* Multiplicative ℤ) (hp : χ μ = Multiplicative.ofAdd 1)
    (hfix : fixingSubgroup G (T.axis h) = Subgroup.zpowers μ)
    (htf : ∀ x : G, x ^ 2 = 1 → x = 1)
    (alt : (∀ g ∈ MulAction.stabilizer G (T.axis h), ∃ n : ℤ,
      ∀ v ∈ T.axis h, g • v = h ^ n • v) ∨ (χ h = 1 ∧ FreeBoundary.RootFree h)) :
    ∃ hc : Commute μ h, Function.Injective (lattice hc) ∧
      MulAction.stabilizer G (T.axis h) = (lattice hc).range ∧
      ∀ a b : ℤ, b ≠ 0 →
        {g : G | g⁻¹ * (μ ^ a * h ^ b) * g ∈ (lattice hc).range} = ((lattice hc).range : Set G) ∧
          Subgroup.centralizer {μ ^ a * h ^ b} = (lattice hc).range := by
  have hs : h ∈ MulAction.stabilizer G (T.axis h) := by
    simp [MulAction.mem_stabilizer_iff, T.smul_axis]
  have hc : Commute μ h :=
    (show Commute h μ from Subgroup.mem_centralizer_singleton_iff.mp
      ((LineStabilizer.reflection_exclusion _ μ χ hp hfix htf).1 hs)).symm
  have hμ : μ ∈ fixingSubgroup G (T.axis h) := hfix ▸ Subgroup.mem_zpowers μ
  have hstab := stabilizer_eq_lattice T hc hfix
    (alt.elim id (fun ⟨hz,hr⟩ => powers_on_axis_of_rootFree T hh χ hp hfix htf hz hr))
  exact ⟨hc,lattice_injective T hh hc χ hp hμ,hstab,transporter_and_centralizer T hh hc hμ hstab⟩

end EmbeddedSurfaces.AxisRigidity

namespace EmbeddedSurfaces.PeripheralEdges
open TauCeti TauCeti.GraphOfGroups MulAction
open scoped Pointwise

/-- For an actual dart in the Bass–Serre tree, the point stabilizer is
the transported edge subgroup. Translating the dart by an element of its
source vertex group centralizing that subgroup preserves its source.
If the translator's square is outside the edge subgroup, stabilizing the
unordered pair is exactly membership in the transported edge subgroup. -/
theorem bassSerre_dart_pair {Γ : SerreGraph} {A : GraphOfGroups Γ} {a b c : Γ.V}
    (p : A.Path ⟨a⟩ ⟨b⟩) (e : b ⟶ c) (l : A.vertexGroup b)
    (hc : ∀ x ∈ (A.αArrow e).range, Commute x l) (hsq : l ^ 2 ∉ (A.αArrow e).range) :
    let j := π₁.vertexHom p
    let d := bassSerreDart p e
    (bassSerreTree A a).src (j l • d) = (bassSerreTree A a).src d ∧
      stabilizer (π₁ A a) ({d, j l • d} : Set (bassSerreTree A a).E) =
        (A.αArrow e).range.map j := by
  let j := π₁.vertexHom p
  let d := bassSerreDart p e
  have he := stabilizer_bassSerreDart p e
  constructor
  · rw [GTree.src_smul, src_bassSerreDart, ← mem_stabilizer_iff, stabilizer_bassSerreVertex]
    exact ⟨l,rfl⟩
  · refine (stabilizer_pair d (j l) ?_ ?_).trans he
    · rw [he]
      rintro _ ⟨u,hu,rfl⟩
      exact (hc u hu).map j
    · rw [he, ← map_pow]
      rintro ⟨u,hu,heq⟩
      exact hsq ((π₁.vertexHom_injective p heq) ▸ hu)

end EmbeddedSurfaces.PeripheralEdges

#print axioms EmbeddedSurfaces.AxisRigidity.axis_criterion
#print axioms EmbeddedSurfaces.AxisRigidity.lattice_injective
#print axioms EmbeddedSurfaces.AxisRigidity.stabilizer_eq_lattice
#print axioms EmbeddedSurfaces.AxisRigidity.transporter_and_centralizer
#print axioms EmbeddedSurfaces.AxisRigidity.powers_on_axis_of_rootFree
#print axioms EmbeddedSurfaces.PeripheralEdges.bassSerre_dart_pair

