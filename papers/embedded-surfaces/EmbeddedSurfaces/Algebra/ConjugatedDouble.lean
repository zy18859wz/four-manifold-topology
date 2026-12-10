import EmbeddedSurfaces.Algebra.DoubleEmbedding
import EmbeddedSurfaces.Algebra.SubgroupAmalgam
import Mathlib.GroupTheory.OrderOfElement

/-! A relative subgroup criterion for a double, with prescribed exponent
on a two-torus edge. The old vertex only needs a character on this edge
and an embedded page subgroup in its kernel. -/
noncomputable section
set_option quotPrecheck false
namespace EmbeddedSurfaces.ConjugatedDouble
open Function Amalgam Alexander DoubleEmbedding
local notation "Z" => Multiplicative ℤ
variable {G K : Type u} [Group G] [Group K] {U : Type v} [Group U]
variable (L : Z × Z →* G) (k : Marking K) (f : U →* G) (C : Subgroup U) (γ : Z ≃* C) (l : K)
local notation "R" => RimSurgery.knotEdge k.meridian
local notation "P" => GroupPushout L R
local notation "small" => edge C.subtype (MonoidHom.inl C Z)
local notation "large" => edge L R
local notation "δ" => (MonoidHom.inr Z Z).comp γ.symm.toMonoidHom
private def leaf : C × Z →* K × Z :=
  ((zpowersHom K l).comp (MonoidHom.snd C Z)).prod (γ.symm.toMonoidHom.comp (MonoidHom.fst C Z))
private def vertex : (b : Bool) → Vertex U (C × Z) b →* Vertex G (K × Z) b
  | false => f
  | true => leaf C γ l
variable (seam : ∀ z : Z, L (1,z) = f (γ z : U))
include seam in
private theorem square (i : Bool) : (vertex f C γ l i).comp (small i) = (large i).comp δ := by
  cases i
  · ext x
    change f (x : U) = L (1,γ.symm x)
    rw [seam,MulEquiv.apply_symm_apply]
  · apply MonoidHom.ext
    intro x
    apply Prod.ext
    · change l ^ (0:ℤ) = k.meridian ^ (0:ℤ); simp
    · rfl

private def acts : Extension C →* P := induced small large δ (vertex f C γ l) (square L k f C γ l seam)

private theorem original (x : U) : acts L k f C γ l seam (incl C x) = left L R (f x) :=
  induced_of small large δ (vertex f C γ l) (square L k f C γ l seam) false x

private theorem stable_image : acts L k f C γ l seam (stable C) = right L R (l,1) := by
  have h := induced_of small large δ (vertex f C γ l) (square L k f C γ l seam) true ((1: C),Multiplicative.ofAdd (1:ℤ))
  change acts L k f C γ l seam (stable C) = right L R (l ^ (1:ℤ),γ.symm 1) at h
  simpa only [zpow_one,map_one] using h

variable (χ : G →* Z) (detect : ∀ z, χ (L z) = z.1) (null : ∀ x, χ (f x) = 1) (hf : Injective f)
variable (zero : k.character l = 1) (infinite : orderOf l = 0)

include seam χ detect hf in
private theorem edge_inj : Injective L := by
  apply (injective_iff_map_eq_one _).mpr
  rintro ⟨a,b⟩ hab
  have ha : a=1 := (detect (a,b)).symm.trans ((congrArg χ hab).trans χ.map_one)
  subst a
  have h := hf ((seam b).symm.trans (hab.trans f.map_one.symm))
  have hb := γ.injective ((Subtype.ext h).trans γ.map_one.symm)
  exact Prod.ext rfl hb

include zero infinite in
private theorem exponent (m n : Z) (e : k.meridian ^ m.toAdd = l ^ n.toAdd) : n=1 := by
  have hm : m=1 := (character_powers k m).symm.trans ((congrArg k.character e).trans (by rw [map_zpow,zero,one_zpow]))
  subst m
  have hn : l ^ n.toAdd = 1 := e.symm.trans (zpow_zero _)
  change n.toAdd = 0
  simpa [infinite] using orderOf_dvd_iff_zpow_eq_one.mpr hn

include χ detect null hf zero infinite in
private theorem faithful : Injective (acts L k f C γ l seam) := by
  apply induced_injective
  · intro i
    cases i
    · exact hf
    · apply (injective_iff_map_eq_one _).mpr
      rintro ⟨c,n⟩ h
      have hc : γ.symm c = 1 := congrArg Prod.snd h
      have hn : l ^ n.toAdd = 1 := congrArg Prod.fst h
      exact Prod.ext (γ.symm.injective (hc.trans γ.symm.map_one.symm))
        (exponent k l zero infinite 1 n ((zpow_zero _).trans hn.symm))
  · rintro (_|_)
    · exact Subtype.val_injective
    · exact fun _ _ h => congrArg Prod.fst h
  · rintro (_|_)
    · exact edge_inj L f C γ seam χ detect hf
    · exact (Rim.proj_split k).injective
  · exact fun _ _ h => γ.symm.injective (congrArg Prod.snd h)
  · rintro (_|_) x hx
    · obtain ⟨⟨m,b⟩,h⟩ := hx
      have hm : m=1 := (detect (m,b)).symm.trans ((congrArg χ h).trans (null x))
      subst m
      exact ⟨γ b,hf ((seam b).symm.trans h)⟩
    · obtain ⟨c,n⟩ := x
      obtain ⟨⟨m,b⟩,h⟩ := hx
      exact ⟨c,Prod.ext rfl (exponent k l zero infinite m n (congrArg Prod.fst h)).symm⟩

include seam χ detect null hf zero infinite in
/-- The full intermediate centralizer extension embeds with its two
specified generator maps. This allows a second surgery along any other
subgroup of the original page. -/
theorem extension_embedding :
    ∃ j : Extension C →* P, Injective j ∧ (∀ x, j (incl C x) = left L R (f x)) ∧
      j (stable C) = right L R (l,1) :=
  ⟨acts L k f C γ l seam,faithful L k f C γ l seam χ detect null hf zero infinite,
    original L k f C γ l seam,stable_image L k f C γ l seam⟩

include seam χ detect null hf zero infinite in
/-- A specified double map with these two vertex restrictions is injective.
The comparison uses the centralizer extension normal form. -/
theorem injective (ρ : Double C →* P)
    (on_left : ∀ x, ρ (left C.subtype C.subtype x) = left L R (f x))
    (on_right : ∀ x, ρ (right C.subtype C.subtype x) = MulAut.conj (right L R (l,1)) (left L R (f x))) :
    Injective ρ := by
  let j := acts L k f C γ l seam
  have e : ρ = j.comp (embed C) := by
    apply Monoid.PushoutI.hom_ext_nonempty
    rintro (_|_)
    · apply MonoidHom.ext; intro x
      exact (on_left x).trans ((congrArg j (embed_left C x)).trans (original L k f C γ l seam x)).symm
    · apply MonoidHom.ext; intro x
      change ρ (right C.subtype C.subtype x) = j (embed C (right C.subtype C.subtype x))
      rw [on_right,embed_right,MulAut.conj_apply,MulAut.conj_apply,map_mul,map_mul,map_inv]
      rw [show j (stable C) = _ from stable_image L k f C γ l seam,show j (incl C x) = _ from original L k f C γ l seam x]
  rw [e]
  exact (faithful L k f C γ l seam χ detect null hf zero infinite).comp (embed_injective C)
end EmbeddedSurfaces.ConjugatedDouble
#print axioms EmbeddedSurfaces.ConjugatedDouble.injective
#print axioms EmbeddedSurfaces.ConjugatedDouble.extension_embedding
