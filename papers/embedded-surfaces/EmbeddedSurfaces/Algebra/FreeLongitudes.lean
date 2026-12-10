import EmbeddedSurfaces.Algebra.SubgroupAmalgam
import EmbeddedSurfaces.Algebra.SurgeryDiagrams
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement

/-! In an indexed amalgam with a common primitive meridian, any one element
of infinite order and character zero in each vertex freely generates a
subgroup together with its counterparts in the other vertices. -/
noncomputable section
namespace EmbeddedSurfaces.Amalgam
open Monoid Monoid.PushoutI Alexander
variable {I : Type*} {K : I → Type*} [∀ i, Group (K i)]
local notation "Z" => Multiplicative ℤ

/-- The edge character computes its exponent. No nonidentity power of an
infinite-order character-zero element can then belong to the edge image. -/
private theorem detects {G : Type*} [Group G] (a : Marking G) (longitude : G)
    (hz : a.character longitude = 1) (hi : orderOf longitude = 0) (n : ℤ)
    (h : longitude ^ n ∈ (powers a).range) : n = 0 := by
  obtain ⟨v,hv⟩ := h
  have e : v = 1 := (character_powers a v).symm.trans
    ((congrArg a.character hv).trans (by rw [map_zpow,hz,one_zpow]))
  have hn : longitude ^ n = 1 := hv.symm.trans (e ▸ (powers a).map_one)
  simpa [hi] using (orderOf_dvd_iff_zpow_eq_one.mpr hn)

theorem free_longitudes (a : ∀ i, Marking (K i)) (longitude : ∀ i, K i)
    (hz : ∀ i, (a i).character (longitude i) = 1) (hi : ∀ i, orderOf (longitude i) = 0) :
    Function.Injective (FreeGroup.lift fun i => of (φ:=fun j => powers (a j)) i (longitude i)) := by
  let triv (_ : I) : PUnit.{1} →* Z := 1
  let elt (i : I) := zpowersHom (K i) (longitude i)
  let large (i : I) := powers (a i)
  have square (i : I) : (elt i).comp (triv i) = (large i).comp (1 : PUnit.{1} →* Z) := by
    ext; simp [triv]
  let J := induced triv large 1 elt square
  have inject : Function.Injective J := by
    apply induced_injective
    · intro i; apply (injective_iff_map_eq_one _).mpr
      intro n hn
      exact detects (a i) _ (hz i) (hi i) n.toAdd ⟨1,((large i).map_one).trans hn.symm⟩
    · exact fun _ => Function.injective_of_subsingleton _
    · exact fun i => (show Function.LeftInverse (a i).character (large i) from character_powers (a i)).injective
    · exact Function.injective_of_subsingleton _
    · intro i n h
      have e : n = 1 := detects (a i) _ (hz i) (hi i) n.toAdd h
      exact e ▸ (triv i).range.one_mem
  let letters := FreeGroup.lift fun i => of (φ:=triv) i (Multiplicative.ofAdd 1)
  let read : PushoutI triv →* FreeGroup I := PushoutI.lift (fun i => zpowersHom _ (FreeGroup.of i)) 1
    (fun i => by ext; simp [triv])
  have l : read.comp letters = MonoidHom.id _ := by
    apply FreeGroup.ext_hom; intro i
    simp only [MonoidHom.comp_apply,letters,FreeGroup.lift_apply_of,read,PushoutI.lift_of]
    exact zpow_one (FreeGroup.of i)
  have inc : Function.Injective letters :=
    (show Function.LeftInverse read letters from fun x => DFunLike.congr_fun l x).injective
  have total : J.comp letters = FreeGroup.lift (fun i => of (φ:=large) i (longitude i)) := by
    apply FreeGroup.ext_hom; intro i
    simp only [MonoidHom.comp_apply,J,letters,FreeGroup.lift_apply_of,induced_of]
    change of (φ:=large) i (longitude i ^ (1:ℤ)) = _
    rw [zpow_one]
  exact total ▸ inject.comp inc
end EmbeddedSurfaces.Amalgam

#print axioms EmbeddedSurfaces.Amalgam.free_longitudes
