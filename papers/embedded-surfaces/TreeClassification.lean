import Rigidity
import EmbeddedSurfaces.Algebra.RecognitionVertices
import EmbeddedSurfaces.Algebra.MeridianConjugacy

/-! Centralizer classification for the action without inversion on a tree.
The derived subgroup of a hyperbolic centralizer fixes every axial dart. -/

namespace EmbeddedSurfaces.TreeClassification
open TauCeti MulAction
open scoped Pointwise commutatorElement
variable {G : Type*} [Group G] (T : GTree G)

private theorem line_translation {x : G} (hx : T.IsHyperbolic x) {c : ℤ → T.V}
    (hd : ∀ m n, T.dist (c m) (c n) = (m - n).natAbs)
    (hs : ∀ n, x • c n = c (n + T.translationLength x)) (hr : Set.range c = T.axis x)
    (g : Subgroup.centralizer {x}) :
    ∃ d : ℤ, ∀ n : ℤ, (g : G) • c n = c (n + d) := by
  have cg := Subgroup.mem_centralizer_singleton_iff.mp g.property
  have mem (n : ℤ) : (g : G) • c n ∈ Set.range c := by
    rw [hr,GTree.smul_mem_axis_iff_of_commute cg.symm,← hr]
    exact Set.mem_range_self n
  choose f hf using mem
  have hi (m n : ℤ) : (f m - f n).natAbs = (m - n).natAbs := by
    rw [← hd,hf,hf,T.dist_smul,hd]
  have h10 := hi 1 0
  rcases (show f 1 - f 0 = 1 ∨ f 1 - f 0 = -1 by omega) with h | h
  · refine ⟨f 0, fun n => (hf _).symm.trans (congrArg c ?_)⟩
    have := hi n 0
    have := hi n 1
    omega
  · have reflect (n : ℤ) : (g : G) • c n = c (f 0 - n) := by
      apply (hf _).symm.trans (congrArg c ?_)
      have := hi n 0
      have := hi n 1
      omega
    have he := congrArg (· • c 0) cg.eq
    simp only [mul_smul,hs,reflect,sub_zero,zero_add] at he
    have hh := hd (f 0 - T.translationLength x) (f 0 + T.translationLength x)
    rw [he,SerreGraph.dist_self] at hh
    have := GTree.translationLength_pos_iff.mpr hx
    omega

/-- The commutator subgroup of a hyperbolic centralizer is abelian when
dart stabilizers are abelian. All its elements fix both chosen axial
vertices and hence a common dart of their geodesic. -/
theorem hyperbolic_metabelian {x : G} (hx : T.IsHyperbolic x)
    (hE : ∀ e : T.E, ∀ g ∈ stabilizer G e, ∀ k ∈ stabilizer G e, Commute g k) :
    ∀ a b : commutator (Subgroup.centralizer ({x} : Set G)), Commute a b := by
  let C := Subgroup.centralizer ({x} : Set G)
  obtain ⟨v,hv⟩ := T.axis_nonempty x
  obtain ⟨c,_,hd,hs,hr⟩ := hx.exists_range_eq_axis hv
  choose t ht using line_translation T hx hd hs hr
  have invact (g : C) (n : ℤ) : (g : G)⁻¹ • c n = c (n - t g) := by
    rw [inv_smul_eq_iff,ht,sub_add_cancel]
  have notEq : c 0 ≠ c 1 := by
    intro he
    have := hd 0 1
    rw [he,SerreGraph.dist_self] at this
    omega
  obtain ⟨e,_,hle⟩ := T.exists_src_eq_and_stabilizer_inf_le notEq
  have fixes : commutator C ≤ (stabilizer G e).comap C.subtype := by
    rw [commutator_def,Subgroup.commutator_le]
    intro a _ b _
    apply hle
    have pair (n : ℤ) : (⁅a,b⁆.val : G) • c n = c n := by
      simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv,mul_smul,invact,ht]
      congr 1
      omega
    exact ⟨pair 0,pair 1⟩
  intro a b
  exact (commute_map_iff (f := C.subtype.comp (commutator C).subtype)
    (C.subtype_injective.comp (commutator C).subtype_injective)).mp
    (hE e _ (fixes a.property) _ (fixes b.property))

/-- An elliptic element either fixes a dart, or its entire centralizer
stabilizes its unique fixed vertex. -/
theorem elliptic_alternatives {x : G} (hx : T.IsElliptic x) :
    (∃ e : T.E, x ∈ stabilizer G e) ∨
      ∃ v : T.V, Subgroup.centralizer {x} ≤ stabilizer G v := by
  classical
  by_cases hedge : ∃ e : T.E, x ∈ stabilizer G e
  · exact Or.inl hedge
  obtain ⟨v,hv⟩ := hx
  refine Or.inr ⟨v,?_⟩
  intro g hg
  change g • v = v
  by_contra h
  obtain ⟨e,_,hle⟩ := T.exists_src_eq_and_stabilizer_inf_le h
  apply hedge ⟨e,hle ⟨?_,hv⟩⟩
  change x • g • v = g • v
  rw [← mul_smul,← (Subgroup.mem_centralizer_singleton_iff.mp hg).eq,mul_smul,hv]

end EmbeddedSurfaces.TreeClassification

namespace EmbeddedSurfaces.TreeClassification
open TauCeti MulAction MarkedRecognition
open scoped commutatorElement
variable {G K : Type*} [Group G] [Group K] (T : GTree G)

/-- If a realizing centralizer for a nonmetabelian label fixes an edge
element, the witness first conjugates into the edge group. The intrinsic
derived-subgroup test survives this conjugation. -/
theorem localizes {μ : G} {m : K} {C : Subgroup G} {u : C}
    (hr : Realizes μ m C u) (nonmeta : ∃ a b : commutator K, ¬Commute a b)
    (A B D : Subgroup G)
    (hV : ∀ v : T.V, ∃ q : G, stabilizer G v = A.map (MulAut.conj q).toMonoidHom ∨
      stabilizer G v = B.map (MulAut.conj q).toMonoidHom)
    (hE : ∀ e : T.E, ∃ q : G, stabilizer G e = D.map (MulAut.conj q).toMonoidHom)
    (abel : ∀ x ∈ D, ∀ y ∈ D, Commute x y)
    (edgeCentral : ∀ x ∈ D, x ∈ commutator G → x ≠ 1 → Subgroup.centralizer {x} ≤ B) :
    ∃ q : G, C ≤ A.map (MulAut.conj q).toMonoidHom ∨ C ≤ B.map (MulAut.conj q).toMonoidHom := by
  obtain ⟨x,hx,hn,hc⟩ := hr.centralizer
  have ell : T.IsElliptic x := by
    by_contra hh
    obtain ⟨s,t,hst⟩ := hr.nonmetabelian nonmeta
    apply hst
    have hmeta := hyperbolic_metabelian T (show T.IsHyperbolic x from hh) (fun e => by
      obtain ⟨q,hq⟩ := hE e
      rw [hq]
      rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
      exact (abel a ha b hb).map _)
    rw [← hc] at hmeta
    exact hmeta _ _
  obtain ⟨e,he⟩ | ⟨v,hv⟩ := elliptic_alternatives T ell
  · obtain ⟨q,hq⟩ := hE e
    rw [hq] at he
    obtain ⟨y,hy,he⟩ := he
    let f := MulAut.conj q
    have hfy : f y = x := he
    have hderived : y ∈ commutator G := by
      have he' : f.symm x = y := (f.symm_apply_eq.mpr hfy.symm)
      rw [← he',← map_commutator_of_surjective (f := f.symm.toMonoidHom) f.symm.surjective]
      exact ⟨x,hx,rfl⟩
    have hne : y ≠ 1 := fun h => hn (hfy.symm.trans (h ▸ f.map_one))
    refine ⟨q,Or.inr ?_⟩
    rw [hc,← hfy]
    intro g hg
    obtain ⟨w,rfl⟩ := f.surjective g
    exact ⟨w,edgeCentral y hy hderived hne (Subgroup.mem_centralizer_singleton_iff.mpr
      ((commute_map_iff f.injective).mp (Subgroup.mem_centralizer_singleton_iff.mp hg))),rfl⟩
  · obtain ⟨q,hq|hq⟩ := hV v
    · exact ⟨q,Or.inl ((hc ▸ hv).trans hq.le)⟩
    · exact ⟨q,Or.inr ((hc ▸ hv).trans hq.le)⟩

end EmbeddedSurfaces.TreeClassification

namespace EmbeddedSurfaces.TreeClassification
open Alexander Amalgam

/-- A nonidentity element of the base edge in the ambient derived group
is a pure rim-circle power. Its centralizer is therefore the actual
product vertex. -/
theorem derived_edge_centralizer {G F : Type u} [Group G] [Group F]
    (a : Marking G) (b : Marking F) (h : G) (hc : Commute a.meridian h)
    (hz : a.character h = 1) (hi : Function.Injective (Rim.oldEdge a h hc))
    (hold : ∀ n : ℤ, n ≠ 0 → ∀ g : G, g⁻¹ * h ^ n * g ∈ (Rim.oldEdge a h hc).range →
      g ∈ (Rim.oldEdge a h hc).range)
    (x : Rim.Pushout a b h hc)
    (he : x ∈ ((left (Rim.oldEdge a h hc) (RimSurgery.knotEdge b.meridian)).comp
      (Rim.oldEdge a h hc)).range)
    (hd : x ∈ commutator _) (hn : x ≠ 1) :
    Subgroup.centralizer {x} = (right (Rim.oldEdge a h hc) (RimSurgery.knotEdge b.meridian)).range := by
  obtain ⟨⟨s,t⟩,rfl⟩ := he
  let i := left (Rim.oldEdge a h hc) (RimSurgery.knotEdge b.meridian)
  let χ := a.character.comp (Rim.toOld a b h hc)
  have hk := Group.Abelianization.commutator_le_ker χ hd
  change a.character (Rim.toOld a b h hc (i (Rim.oldEdge a h hc (s,t)))) = 1 at hk
  rw [show Rim.toOld a b h hc (i (Rim.oldEdge a h hc (s,t))) = _ from retract_left _ _ _ _ _,
    Rim.character_oldEdge a h hc hz] at hk
  obtain rfl : s = 1 := hk
  have ht : t.toAdd ≠ 0 := by
    intro h0
    obtain rfl : t = 1 := Multiplicative.toAdd.injective h0
    exact hn (map_one _)
  change Subgroup.centralizer {i (Rim.oldEdge a h hc (1,t))} = _
  rw [show i (Rim.oldEdge a h hc (1,t)) = _ from edge_identification _ _ _]
  have edgecalc : RimSurgery.knotEdge b.meridian (1,t) = (1,t) := Prod.ext (zpow_zero _) rfl
  rw [edgecalc]
  apply AmalgamCentralizer.rim_circle_centralizer (Rim.oldEdge a h hc) b.meridian hi
    (Rim.proj_split b).injective t.toAdd
  change ∀ g : G, g⁻¹ * (a.meridian ^ (0 : ℤ) * h ^ t.toAdd) * g ∈ _ → _
  simpa using hold t.toAdd ht

end EmbeddedSurfaces.TreeClassification

#print axioms EmbeddedSurfaces.TreeClassification.hyperbolic_metabelian
#print axioms EmbeddedSurfaces.TreeClassification.elliptic_alternatives
#print axioms EmbeddedSurfaces.TreeClassification.localizes
#print axioms EmbeddedSurfaces.TreeClassification.derived_edge_centralizer
