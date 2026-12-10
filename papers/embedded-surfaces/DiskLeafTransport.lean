import SeamTransport
import FiniteDiskAbsence

/-! The leaf case of the initial boundary transporter in the actual indexed
common-meridian amalgam, using malnormality inside the genuine knot factor. -/
namespace EmbeddedSurfaces.SeamTransport
open Alexander Amalgam SeedDiskCentralizer FiniteDiskAbsence
universe u
local notation "Z" => Multiplicative ℤ
variable {A : Type*} [Group A]
/-- The ordinary malnormality condition, written in transporter form. -/
def Malnormal (H : Subgroup A) : Prop :=
  ∀ g : A, ∀ x ∈ H, x ≠ 1 → g⁻¹*x*g ∈ H → g ∈ H

theorem clean_equiv {A B : Type*} [Group A] [Group B] (a : Marking A) (b : Marking B)
    (e : A ≃* B) (mark : e a.meridian = b.meridian) (x : A) (y : B) (eqn : e x = y)
    (c : Commute a.meridian x) (d : Commute b.meridian y) (hy : Clean b y d) : Clean a x c := by
  have inc (z : Z×Z) : e (Rim.oldEdge a x c z) = Rim.oldEdge b y d z := by
    change e (a.meridian ^ z.1.toAdd * x ^ z.2.toAdd) = b.meridian ^ z.1.toAdd * y ^ z.2.toAdd
    rw [map_mul,map_zpow,map_zpow,mark,eqn]
  intro m n hn g hg
  obtain ⟨z,hz⟩ := hg
  have h := congrArg e hz
  rw [inc] at h
  have h' : Rim.oldEdge b y d z = (e g)⁻¹*(b.meridian^m*y^n)*e g := by
    simpa only [map_mul,map_inv,map_zpow,mark,eqn] using h
  obtain ⟨v,hv⟩ := hy m n hn (e g) ⟨z,h'⟩
  exact ⟨v,e.injective ((inc v).trans hv)⟩

private theorem local_leaf {K : Type u} [Group K] (a : Marking K) (ell : K) (hc : Commute a.meridian ell)
    (indep : ∀ b : ℤ, b ≠ 0 → ell^b ∉ Subgroup.zpowers a.meridian)
    (mal : Malnormal (Rim.oldEdge a ell hc).range) :
    Clean a ell hc ∧ ∀ m n : ℤ, n ≠ 0 → ∀ q : K,
      MulAut.conj q (a.meridian^m * ell^n) ∉ (powers a).range := by
  let E := (Rim.oldEdge a ell hc).range
  have mem (m n : ℤ) : a.meridian^m*ell^n ∈ E := ⟨(Multiplicative.ofAdd m,Multiplicative.ofAdd n),rfl⟩
  have non (m n : ℤ) (hn : n ≠ 0) : a.meridian^m*ell^n ≠ 1 := by
    intro he
    apply indep n hn
    exact ⟨-m,(zpow_neg ..).trans (inv_eq_of_mul_eq_one_right he)⟩
  refine ⟨fun m n hn g hg => mal g _ (mem m n) (non m n hn) hg,?_⟩
  intro m n hn q hh
  obtain ⟨z,hz⟩ := hh
  have hz' : a.meridian^z.toAdd = q*(a.meridian^m*ell^n)*q⁻¹ := hz
  have hq : q⁻¹ ∈ E := mal q⁻¹ _ (mem m n) (non m n hn) (by
    rw [inv_inv,← hz']; simpa only [zpow_zero,mul_one] using mem z.toAdd 0)
  have comm {u v : K} (hu : u ∈ E) (hv : v ∈ E) : Commute u v := by
    obtain ⟨s,rfl⟩ := hu; obtain ⟨t,rfl⟩ := hv
    exact (Commute.all s t).map _
  have eq : a.meridian^z.toAdd = a.meridian^m*ell^n := by
    rw [hz',(comm (E.inv_mem_iff.mp hq) (mem m n)).eq,mul_inv_cancel_right]
  apply indep n hn
  use -m+z.toAdd
  change a.meridian ^ (-m+z.toAdd) = ell^n
  rw [zpow_add,zpow_neg,eq,inv_mul_cancel_left]

/-- The meridian-longitude peripheral lattice of any old factor retains
the full mixed-power transporter property in the indexed disk amalgam. -/
theorem leaf_clean {I : Type} {K : I → Type u} [∀ j, Group (K j)] (a : ∀ j, Marking (K j))
    (p : ∀ j, Peripheral (a j)) (i : I)
    (mal : Malnormal (Rim.oldEdge (a i) (p i).longitude (p i).commutes).range) :
    Clean (marking a) (horizontal a p (FreeGroup.of i)) (horizontal_commutes a p _) := by
  let t := tailMark a i
  let v := splitAt a i
  let L := left (powers (a i)) (powers t)
  let B := Disk.marking (a i) t
  let y := L (p i).longitude
  have he : v (horizontal a p (FreeGroup.of i)) = y := by rw [horizontal_letter]; exact splitAt_here .. 
  have hc : Commute B.meridian y := (p i).commutes.map L
  apply clean_equiv (marking a) B v (splitAt_meridian a i) _ y he _ hc
  obtain ⟨h,none⟩ := local_leaf (a i) (p i).longitude (p i).commutes (p i).independent mal
  exact clean_old_vertex (powers (a i)) (powers t) (Function.LeftInverse.injective (character_powers (a i)))
    (Function.LeftInverse.injective (character_powers t)) (Disk.toOld (a i) t) (fun _ => retract_left ..)
    (a i) B rfl _ _ hc h none

end EmbeddedSurfaces.SeamTransport
