module

public import Brunnian.EdgeCover.Words
public import Brunnian.Pinch.Model
public import Brunnian.Bouquet.FreeTest
public import Brunnian.Bouquet.WedgePi

/-!
# The basis of the fundamental group of the rose

A discrete covering gives a homomorphism with prescribed generator
values. Projection from the mixed wedge gives an upper bound on the
number of generators. The free group calculation identifies the two.
-/

@[expose] public section
noncomputable section
namespace Brunnian.EdgeCover
open Set Function Topology Filter unitInterval Bouquet Appendix Pinch

abbrev Rose (m : ℕ) := Wedge () (Fin m)
def vertex (m : ℕ) : Rose m := Wedge.base () (Fin m) ()

variable {m : ℕ}

theorem surjective_letters {ι H : Type} [Group H] {π : H →* FreeGroup ι}
    (h : ∀ i, ∃ g, π g = FreeGroup.of i) : Surjective π := by
  choose f hf using h
  have e : π.comp (FreeGroup.lift f) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply,FreeGroup.lift_apply_of,hf]
    rfl
  exact fun x => ⟨_,DFunLike.congr_fun e x⟩

theorem rose_read (m : ℕ) :
    ∃ χ : FundamentalGroup (Rose m) (vertex m) →* FreeGroup (Fin m),
      ∀ i, χ (loopClass (roseLoop i)) = FreeGroup.of i :=
  (Wedge.graph () (Fin m)).read_loops FreeGroup.of () roseLoop (fun _ _ => rfl)

def forget (m : ℕ) : C(Wedge (clusterBase 1 m) (Fin m), Rose m) := by
  have h (z : Wedge (clusterBase 1 m) (Fin m)) :
      z.val.2 = (fun _ => 1) ∨ () = () ∧ ∃ i, ∀ j, j ≠ i → z.val.2 j = 1 :=
    z.property.imp_right fun e => ⟨rfl,e.2⟩
  exact ⟨fun z => ⟨((),z.val.2),h z⟩,by fun_prop⟩

def sectionMap (m : ℕ) : C(Rose m,Wedge (clusterBase 1 m) (Fin m)) := by
  have h (z : Rose m) :
      z.val.2 = (fun _ => 1) ∨ clusterBase 1 m = clusterBase 1 m ∧
        ∃ i, ∀ j, j ≠ i → z.val.2 j = 1 :=
    z.property.imp_right fun e => ⟨rfl,e.2⟩
  exact ⟨fun z => ⟨(clusterBase 1 m,z.val.2),h z⟩,by fun_prop⟩

theorem rose_rank (m : ℕ) :
    ∃ q : FreeGroup (Fin m) →* FundamentalGroup (Rose m) (vertex m), Surjective q := by
  have e : (forget m).comp (sectionMap m) = ContinuousMap.id _ := by
    ext1 z
    exact Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl)
  have h := onto_of_right_inverse (j := forget m) (r := sectionMap m)
    (by rw [e]) (vertex m)
  obtain ⟨q,hq⟩ := wedge_generators (n := 1) le_rfl (sectionMap m (vertex m))
  exact ⟨(FundamentalGroup.map (forget m) (sectionMap m (vertex m))).comp q,h.comp hq⟩

theorem rose_basis (m : ℕ) :
    ∃ χ : FundamentalGroup (Rose m) (vertex m) ≃* FreeGroup (Fin m),
      ∀ i, χ (loopClass (roseLoop i)) = FreeGroup.of i := by
  obtain ⟨q,hq⟩ := rose_rank m
  obtain ⟨χ,hχ⟩ := rose_read m
  have onto := surjective_letters (π := χ) (fun i => ⟨_,hχ i⟩)
  exact ⟨MulEquiv.ofBijective χ (bijective_of_rank_bound hq onto),hχ⟩

end Brunnian.EdgeCover
