import EmbeddedSurfaces.Algebra.OddDoublePresentation
import EmbeddedSurfaces.Geometry.SeedCircleRegions

/-! In odd rank the actual closed seed surface group is the HNN extension
of the double of the two marked page groups. The chosen letter goes out
across the other circle and returns across the south circle. -/
noncomputable section
open Set Topology Function OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Seed.PageCover
open PageBoundary ProductMarking
variable (r : ℕ)
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "D" => oddRegions r
local notation "P" => cover D
local notation "C₁" => (peripheral D false).range
local notation "C₂" => (peripheral D true).range
local notation "H" => OddDouble.Surface C₁ C₂
local notation "u" => OddDouble.upper C₁ C₂
local notation "v" => OddDouble.lower C₁ C₂
local notation "τ" => OddDouble.stableLoop C₁ C₂
local notation "a" => (P).fromU.comp (vertex (g:=2*r+1) true).symm.toMonoidHom
local notation "b" => ((P).fromV ()).comp (vertex (g:=2*r+1) false).symm.toMonoidHom
local notation "t" => (P).stableLetter () true

private theorem trivialLetter : (P).stableLetter () false=1 := by
  simpa only [show (P).preferred=false from odd_preferred r] using (P).stableLetter_preferred ()

private theorem wallRelation (j : Bool) (x : (P).OverlapGroup () j) :
    a (peripheral D j x)=MulAut.conj ((P).stableLetter () j) (b (peripheral D j x)) := by
  obtain ⟨L,R⟩ := attaching_maps D j x
  have hL := congrArg (vertex (g:=2*r+1) true).symm L
  have hR := congrArg (vertex (g:=2*r+1) false).symm R
  simp only [MulEquiv.symm_apply_apply] at hL hR
  change (P).fromU ((vertex true).symm _) = MulAut.conj _ ((P).fromV () ((vertex false).symm _))
  rw [←hL,←hR]
  exact (P).compat () j x

private def fromOdd : H →* Loops _ (P).basepoint :=
  OddDouble.fromPages C₁ C₂ a b t (by
    rintro ⟨_,x,rfl⟩
    have hh := wallRelation r false x
    rw [trivialLetter] at hh
    rw [map_one] at hh
    exact hh) (by
    rintro ⟨_,x,rfl⟩
    exact wallRelation r true x)

private theorem from_upper (x) : fromOdd r (u x)=a x := OddDouble.fromPages_upper .. 
private theorem from_lower (x) : fromOdd r (v x)=b x := OddDouble.fromPages_lower ..
private theorem from_letter : fromOdd r τ=t := OddDouble.fromPages_letter ..

private theorem compatibleOdd :
    (P).Compatible ((u).comp (vertex true).toMonoidHom)
      (fun _ => (v).comp (vertex false).toMonoidHom) (fun _ j => if j then τ else 1) := by
  constructor
  · intro i; simp only [show (P).preferred=false from odd_preferred r]; rfl
  · rintro ⟨⟩ j x
    obtain ⟨L,R⟩ := attaching_maps D j x
    change u (vertex true _) = MulAut.conj (if j then τ else 1) (v (vertex false _))
    rw [L,R]
    cases j with
    | false => simpa using OddDouble.preferred_relation C₁ C₂ ⟨peripheral D false x,⟨x,rfl⟩⟩
    | true => exact OddDouble.other_relation C₁ C₂ ⟨peripheral D true x,⟨x,rfl⟩⟩

private def toOdd := ((P).mapping (compatibleOdd r)).choose
private theorem to_upper (x : (P).CenterGroup) : toOdd r ((P).fromU x)=u (vertex true x) :=
  DFunLike.congr_fun ((P).mapping (compatibleOdd r)).choose_spec.1.1 x
private theorem to_lower (x : (P).SideGroup ()) : toOdd r ((P).fromV () x)=v (vertex false x) :=
  DFunLike.congr_fun (((P).mapping (compatibleOdd r)).choose_spec.1.2.1 ()) x
private theorem to_letter (j : Bool) :
    toOdd r ((P).stableLetter () j)=(if j then τ else 1) :=
  ((P).mapping (compatibleOdd r)).choose_spec.1.2.2 () j

private def wallHNN : Loops _ (P).basepoint ≃* H := by
  have BA : (fromOdd r).comp (toOdd r)=MonoidHom.id _ := by
    apply (P).unique_lift
    · ext x
      change fromOdd r (toOdd r ((P).fromU x))=(P).fromU x
      rw [to_upper,from_upper]; exact congrArg (P).fromU ((vertex true).symm_apply_apply x)
    · rintro ⟨⟩; ext x
      change fromOdd r (toOdd r ((P).fromV () x))=(P).fromV () x
      rw [to_lower,from_lower]; exact congrArg ((P).fromV ()) ((vertex false).symm_apply_apply x)
    · rintro ⟨⟩ j
      change fromOdd r (toOdd r ((P).stableLetter () j))=(P).stableLetter () j
      rw [to_letter]
      cases j <;> simp [from_letter,trivialLetter]
  have AB : (toOdd r).comp (fromOdd r)=MonoidHom.id _ := by
    apply OddDouble.pages_ext
    · intro x; change toOdd r (fromOdd r (u x))=u x
      rw [from_upper]
      change toOdd r ((P).fromU ((vertex true).symm x))=_
      rw [to_upper,MulEquiv.apply_symm_apply]
    · intro x; change toOdd r (fromOdd r (v x))=v x
      rw [from_lower]
      change toOdd r ((P).fromV () ((vertex false).symm x))=_
      rw [to_lower,MulEquiv.apply_symm_apply]
    · change toOdd r (fromOdd r τ)=τ
      rw [from_letter,to_letter]; rfl
  exact {toOdd r with invFun := fromOdd r, left_inv := DFunLike.congr_fun BA, right_inv := DFunLike.congr_fun AB}

/-- Full surface-group equivalence for odd rank, normalized on the two
physical pages and the nonpreferred geometric bridging loop. -/
def oddHNN : Loops (surface (2*r+1)) ((surfaceEquiv _).symm (P).basepoint) ≃* H :=
  (groupEquiv D).trans (wallHNN r)

theorem odd_upper (x : (P).CenterGroup) :
    oddHNN r ((groupEquiv D).symm ((P).fromU x)) = u (vertex true x) := by
  simp [oddHNN,wallHNN,to_upper]
theorem odd_lower (x : (P).SideGroup ()) :
    oddHNN r ((groupEquiv D).symm ((P).fromV () x)) = v (vertex false x) := by
  simp [oddHNN,wallHNN,to_lower]
theorem odd_letter :
    oddHNN r ((groupEquiv D).symm t)=τ := by simp [oddHNN,wallHNN,to_letter]
end EmbeddedSurfaces.Geometry.Seed.PageCover
#print axioms EmbeddedSurfaces.Geometry.Seed.PageCover.oddHNN
#print axioms EmbeddedSurfaces.Geometry.Seed.PageCover.odd_upper
#print axioms EmbeddedSurfaces.Geometry.Seed.PageCover.odd_lower
#print axioms EmbeddedSurfaces.Geometry.Seed.PageCover.odd_letter
