import EmbeddedSurfaces.Algebra.SubgroupAmalgam
import EmbeddedSurfaces.Algebra.AmalgamCentralizer
import EmbeddedSurfaces.Algebra.SurgeryDiagrams
import Mathlib.GroupTheory.FreeGroup.Basic

/-! The meridional centralizer in the preliminary disk-knot amalgam.
The independent longitude elements give an actual embedded free group,
and adjoining the common meridian gives the entire centralizer. -/
namespace EmbeddedSurfaces.SeedDiskCentralizer
open Alexander Monoid Monoid.PushoutI
universe u v
variable {I : Type v} {K : I → Type u} [∀ i, Group (K i)]
local notation "Z" => Multiplicative ℤ

structure Peripheral (a : Marking (K i)) where
  longitude : K i
  nullHomology : a.character longitude = 1
  commutes : Commute a.meridian longitude
  independent : ∀ n : ℤ, n ≠ 0 → longitude ^ n ∉ Subgroup.zpowers a.meridian
  centralizer : ∀ g : K i, Commute g a.meridian → ∃ m n : ℤ, g = a.meridian ^ m * longitude ^ n

variable (a : ∀ i, Marking (K i)) (p : ∀ i, Peripheral (a i))
abbrev edge (i : I) := powers (a i)
abbrev Ambient := PushoutI (edge a)
abbrev μ : Ambient a := base (edge a) (Multiplicative.ofAdd 1)

def marking : Marking (Ambient a) where
  meridian := μ a
  character := lift (fun i => (a i).character) (MonoidHom.id Z)
    (fun i => MonoidHom.ext (character_powers (a i)))
  positive := lift_base ..

abbrev small (_ : I) : PUnit.{1} →* Z := 1
abbrev smallGroup (I : Type v) := PushoutI (@small I)

def letters : FreeGroup I →* smallGroup I :=
  FreeGroup.lift fun i => of (φ := small) i (Multiplicative.ofAdd 1)

private def readLetters : smallGroup I →* FreeGroup I :=
  lift (fun i => zpowersHom _ (FreeGroup.of i)) 1 (fun _ => by ext; simp)

theorem letters_injective : Function.Injective (letters (I := I)) := by
  have h : readLetters.comp (letters (I := I)) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro i
    simp only [MonoidHom.comp_apply,letters,FreeGroup.lift_apply_of,readLetters,lift_of]
    exact zpow_one (FreeGroup.of i)
  exact (fun u v eqn => (DFunLike.congr_fun h u).symm.trans ((congrArg readLetters eqn).trans (DFunLike.congr_fun h v)))

private abbrev longitudeHom (i : I) := zpowersHom (K i) (p i).longitude
private theorem square (i : I) : (longitudeHom a p i).comp (small i) = (edge a i).comp (1 : PUnit.{1} →* Z) := by
  ext; simp

private def inclusion := Amalgam.induced (@small I) (edge a) (1 : PUnit.{1} →* Z) (longitudeHom a p) (square a p)

private theorem inclusion_injective : Function.Injective (inclusion a p) := by
  apply Amalgam.induced_injective
  · intro i
    apply (injective_iff_map_eq_one _).mpr
    intro n hn
    by_contra h
    apply (p i).independent n.toAdd h
    exact ⟨0,(zpow_zero _).trans hn.symm⟩
  · exact fun _ => Function.injective_of_subsingleton _
  · exact fun i => (show Function.LeftInverse (a i).character (edge a i) from character_powers (a i)).injective
  · exact Function.injective_of_subsingleton _
  · intro i n h
    have hnp : n = 1 := by
      by_contra hn
      apply (p i).independent n.toAdd hn
      obtain ⟨z,hz⟩ := h
      exact ⟨z.toAdd,hz⟩
    exact hnp ▸ (small i).range.one_mem

/-- Map the i-th free generator to the longitude in the i-th disk knot
factor, with the common positive meridian already identified. -/
def horizontal : FreeGroup I →* Ambient a := (inclusion a p).comp letters

theorem horizontal_letter (i : I) : horizontal a p (FreeGroup.of i) = of i (p i).longitude := by
  simp only [horizontal,letters,FreeGroup.lift_apply_of,MonoidHom.comp_apply,inclusion,Amalgam.induced_of]
  change of (φ := edge a) i ((p i).longitude ^ (1:ℤ)) = _
  rw [zpow_one]

theorem horizontal_injective : Function.Injective (horizontal a p) :=
  (inclusion_injective a p).comp letters_injective

theorem horizontal_zero (g : FreeGroup I) : (marking a).character (horizontal a p g) = 1 := by
  have h : (marking a).character.comp (horizontal a p) = 1 := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply,horizontal_letter]
    exact (show (marking a).character (of i (p i).longitude) = (a i).character (p i).longitude from lift_of (fun i => (a i).character) (MonoidHom.id Z) (fun i => MonoidHom.ext (character_powers (a i))) _).trans (p i).nullHomology
  exact DFunLike.congr_fun h g

theorem horizontal_commutes (g : FreeGroup I) : Commute (μ a) (horizontal a p g) := by
  induction g using FreeGroup.induction_on with
  | one => simp
  | of i =>
    rw [horizontal_letter,μ,← of_apply_eq_base (edge a) i]
    simpa [edge,powers] using ((p i).commutes.map (of (φ := edge a) i))
  | inv_of g h => simpa only [map_inv] using h.inv_right
  | mul g h hg hh => simpa only [map_mul] using hg.mul_right hh

/-- Product coordinates place the meridian first and the freely generated
longitude subgroup second. -/
def coordinates : Z × FreeGroup I →* Ambient a :=
  (base (edge a)).noncommCoprod (horizontal a p) (fun n g => by
    have he : base (edge a) n = μ a ^ n.toAdd := MonoidHom.apply_mint _ _ _
    rw [he]; exact (horizontal_commutes a p g).zpow_left _)

theorem coordinates_injective : Function.Injective (coordinates a p) := by
  apply (injective_iff_map_eq_one _).mpr
  rintro ⟨n,g⟩ h
  change base (edge a) n * horizontal a p g = 1 at h
  have hχ := congrArg (marking a).character h
  rw [map_mul,horizontal_zero,map_one,mul_one] at hχ
  have hn : n = 1 := (show (marking a).character (base (edge a) n) = n from lift_base (fun i => (a i).character) (MonoidHom.id Z) (fun i => MonoidHom.ext (character_powers (a i))) n).symm.trans hχ
  subst n
  rw [map_one,one_mul] at h
  exact Prod.ext rfl (horizontal_injective a p (h.trans (map_one _).symm))

private theorem local_transporter (i : I) (g : K i) (h : g⁻¹ * edge a i (Multiplicative.ofAdd 1) * g ∈ (edge a i).range) :
    Commute g (edge a i (Multiplicative.ofAdd 1)) := by
  obtain ⟨n,hn⟩ := h
  have hz := congrArg (a i).character hn
  change (a i).character (powers (a i) n) = _ at hz
  rw [character_powers,map_mul,map_mul,map_inv,show (a i).character (edge a i (Multiplicative.ofAdd 1)) = _ from
    character_powers (a i) (Multiplicative.ofAdd 1)] at hz
  have hn' : n = Multiplicative.ofAdd 1 := hz.trans (by simp [mul_comm])
  rw [hn'] at hn
  exact (show g * _ = _ * g from by simpa only [← mul_assoc,mul_inv_cancel,one_mul] using congrArg (g * ·) hn)

theorem centralizer_eq [Nonempty I] : Subgroup.centralizer {μ a} = (coordinates a p).range := by
  have hg := (AmalgamCentralizer.fixed_edge_centralizer (edge a)
    (fun i => (show Function.LeftInverse (a i).character (edge a i) from character_powers (a i)).injective)
    (Multiplicative.ofAdd 1) (fun _ => Commute.all ..) (local_transporter a)).1
  apply le_antisymm
  · rw [μ,hg]
    apply iSup_le
    rintro i _ ⟨g,hg,rfl⟩
    have he : edge a i (Multiplicative.ofAdd 1) = (a i).meridian := zpow_one _
    obtain ⟨m,n,rfl⟩ := (p i).centralizer g (he ▸ Subgroup.mem_centralizer_singleton_iff.mp hg)
    refine ⟨(Multiplicative.ofAdd m,FreeGroup.of i ^ n),?_⟩
    change base (edge a) _ * horizontal a p _ = _
    rw [← of_apply_eq_base (edge a) i,map_zpow,horizontal_letter,map_mul,map_zpow]
    simp only [edge,powers_apply,map_zpow]
    rfl
  · rintro _ ⟨⟨n,g⟩,rfl⟩
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    change Commute (base (edge a) n * horizontal a p g) (μ a)
    apply Commute.mul_left _ (horizontal_commutes a p g).symm
    exact (Commute.all n (Multiplicative.ofAdd 1)).map _

/-- The complete positively marked preliminary centralizer, including its
free longitude factor. -/
noncomputable def centralizerEquiv [Nonempty I] : Z × FreeGroup I ≃* Subgroup.centralizer {μ a} :=
  (MonoidHom.ofInjective (coordinates_injective a p)).trans (MulEquiv.subgroupCongr (centralizer_eq a p).symm)

end EmbeddedSurfaces.SeedDiskCentralizer
