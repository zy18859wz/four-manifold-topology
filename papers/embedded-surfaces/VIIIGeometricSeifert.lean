import VIIIClassicalSupply
import VIIIUniversalOrientation

/-! A geometric interpretation of Seifert matrices on the actual oriented
three-sphere. Rows measure linking with oriented basis curves and columns
are positive push-offs. The transpose convention therefore agrees with
column vectors and the presentation tV−Vᵀ. -/
noncomputable section
open Set Function Topology Filter CategoryTheory Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace EmbeddedSurfaces.Geometry.KnotChoice.SeifertGeometry
open ClassicalSupply TauCeti.HurewiczOne
abbrev S₁ := StandardSphere 1
abbrev S₃ := StandardSphere 3
noncomputable def round (k : ℕ) : Orientation (k+1) (StandardSphere (k+1)) :=
  (LocalOrientation.roundOrientation k).exists.choose

theorem round_positive (k : ℕ) : IsRoundOrientation (round k) :=
  (LocalOrientation.roundOrientation k).exists.choose_spec

theorem round_unique {k : ℕ} {o : Orientation (k+1) (StandardSphere (k+1))} (h : IsRoundOrientation o) :
    o=round k := (LocalOrientation.roundOrientation k).unique h (round_positive k)

private def hit (p : Fin 3→ℝ) : Prop := p 2=0
private def edge (p : Fin 3→ℝ) : Prop := p 1=0 ∧ p 2=0

/-- A compact connected locally flat spanning surface with boundary K,
a product thickening, and a sign test at one boundary point. The
boundary coordinate increases along K, the second coordinate points
into the page, and the third points toward the chosen positive side. -/
structure Page (K : ClassicalKnot) where
  space : Set S₃
  compact : IsCompact space
  connected : _root_.IsConnected space
  contains : range K.val ⊆ space
  localModel : ∀ x∈space,∃ v : C(Fin 3→ℝ,S₃), IsOpenEmbedding v ∧ v 0=x ∧
    (∀ z,v z∈space ↔ hit z ∧ (x∈range K.val → 0≤z 1)) ∧
    (∀ z,v z∈range K.val ↔ x∈range K.val ∧ edge z)
  collar : C(space × ℝ,S₃)
  collarEmbedding : IsEmbedding collar
  center : ∀ p : space,collar (p,0)=p.val
  positive : ∃ (u : C(Fin 1→ℝ,S₁)) (v : C(Fin 3→ℝ,S₃)),
    PositiveChart (round 0) u ∧ PositiveChart (round 2) v ∧
    (∀ t,v ![t,0,0]=K.val (u ![t])) ∧
    (∀ x,v x∈space ↔ hit x ∧ 0≤x 1) ∧
    (∀ᶠ t in 𝓝 (0:ℝ),collar (⟨K.val (u 0),contains (mem_range_self _)⟩,t)=v ![0,0,t])

/-- The signed linking functional on the actual open complement of one
oriented basis knot. It sends a positively oriented small disk boundary
to 1 under the integral degree-one Hurewicz map. -/
def Links (K : ClassicalKnot) (l : Homology 1 (OpenComplement K.val) ≃ₗ[ℤ] ℤ) : Prop :=
  letI := complement_connected K
  ∃ (p : OpenComplement K.val) (m : Path p p),
    IsPositiveMeridian K.val (round 0) (round 2) m.toContinuousMap ∧
    l (hurewiczHomologyAddEquiv (X:=TopCat.of (OpenComplement K.val)) p
      (.ofMul (Group.Abelianization.of (FundamentalGroup.fromPath (.mk m)))))=1

theorem linking_exists (gens : PositiveGenerator (round 0) (round 2)) (K : ClassicalKnot) :
    ∃ l,Links K l := by
  letI:=complement_connected K
  obtain ⟨p,m,hm,e,one⟩:=gens K
  let h:=hurewiczHomologyAddEquiv (X:=TopCat.of (OpenComplement K.val)) p
  refine ⟨(h.symm.trans e.toAdditive).toIntLinearEquiv,p,m,hm,?_⟩
  change (e ((h.symm (h _)).toMul)).toAdd=1
  rw [h.symm_apply_apply]
  exact congrArg Multiplicative.toAdd one

/-- A geometric choice of simple oriented basis curves of H₁ of the
page. The positive push is at time one of the embedded product. -/
structure BasisCurves {K : ClassicalKnot} (P : Page K) (n : ℕ) where
  curve : Fin n→C(S₁,P.space)
  embedded : ∀ i,IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (fun x=>(curve i x).val)
  interior : ∀ i x,(curve i x).val ∉range K.val
  basis : Module.Basis (Fin n) ℤ (Homology 1 P.space)
  classes : ∀ i,basis i=(integralHomology 1).map (TopCat.ofHom (curve i)) (round 0 1)

def BasisCurves.knot {K} {P : Page K} {n} (b : BasisCurves P n) (i : Fin n) : ClassicalKnot :=
  ⟨_,b.embedded i⟩

def BasisCurves.parallel {K} {P : Page K} {n} (b : BasisCurves P n) (i j : Fin n) :
    C(S₁,OpenComplement (b.knot i).val) where
  toFun x := ⟨P.collar (b.curve j x,1),by
    rintro ⟨t,eqn⟩
    have same : P.collar (b.curve i t,0)=P.collar (b.curve j x,1) := (P.center _).trans eqn
    exact zero_ne_one (congrArg Prod.snd (P.collarEmbedding.injective same))⟩
  continuous_toFun := (P.collar.continuous.comp ((b.curve j).continuous.prodMk continuous_const)).subtype_mk _

/-- The displayed matrix consists of actual signed linking numbers.
Unimodular rebasings allow arbitrary integral homology bases. -/
inductive IsSeifert (K : ClassicalKnot) : Seifert.Form→Prop where
  | geometric (P : Page K) (n : ℕ) (b : BasisCurves P n)
      (l : ∀ i,Homology 1 (OpenComplement (b.knot i).val) ≃ₗ[ℤ] ℤ)
      (signed : ∀ i,Links (b.knot i) (l i)) :
      IsSeifert K ⟨n,fun i j=>l i ((integralHomology 1).map (TopCat.ofHom (b.parallel i j)) (round 0 1))⟩
  | change {V} (h : IsSeifert K V) (U : (Matrix (Fin V.rank) (Fin V.rank) ℤ)ˣ) :
      IsSeifert K ⟨V.rank,Seifert.congruence U V.pairing⟩

/-- Existence of an actual locally flat Seifert surface and a geometric
integral basis on it gives a Seifert matrix for every parametrized knot. -/
theorem exists_form (gens : PositiveGenerator (round 0) (round 2))
    (surfaces : ∀ K,∃ (P : Page K) (n : ℕ),Nonempty (BasisCurves P n)) (K : ClassicalKnot) :
    ∃ V,IsSeifert K V := by
  obtain ⟨P,n,⟨b⟩⟩:=surfaces K
  choose l signed using fun i=>linking_exists gens (b.knot i)
  exact ⟨_,.geometric P n b l signed⟩

end EmbeddedSurfaces.Geometry.KnotChoice.SeifertGeometry
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SeifertGeometry.round_unique
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SeifertGeometry.linking_exists
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SeifertGeometry.exists_form
