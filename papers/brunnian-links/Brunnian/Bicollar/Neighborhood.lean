module

public import Brunnian.Bicollar.Sides

/-!
# A bicollar of the interior disjoint from the rim

Every compact spanning disk has arbitrarily small open neighborhoods of
its interior in the sphere that are simply connected with connected sides.
The chosen defining function supplies the sign on each side.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bicollar
open Set Function Topology

structure Neighborhood (b : V → V) (F : V → ℝ) (O W : Region) : Prop where
  sub : W ⊆ O
  opened : ∃ U, IsOpen U ∧ W = sphere 4 ∩ U
  around : b '' disk 3 \ b '' sphere 2 ⊆ W
  rim : Disjoint W (b '' sphere 2)
  simple : IsSimplyConnected W
  positive : IsPathConnected (W ∩ {x | 0 < F x})
  negative : IsPathConnected (W ∩ {x | F x < 0})
  level : ∀ x ∈ W, F x = 0 ↔ x ∈ b '' disk 3

variable {b : V → V} {F : V → ℝ} {O : Region}

theorem neighborhood (D : Disks.Parametrized) (hb : IsEmb b (disk 3) (sphere 4))
    (hF : Bing.Coorients F (b '' disk 3)) (ho : IsOpen O) (h : b '' disk 3 ⊆ O) :
    ∃ W, Neighborhood b F O W := by
  obtain ⟨w⟩ := flatten D hb
  obtain ⟨c,p⟩ := w.strip hF ho h
  have hi : slab c ⊆ plane 4 := inter_subset_left
  have im := w.diff.toIsEmb.on_image hi rfl
  refine ⟨w.f '' slab c,mapsTo_iff_image_subset.mp (fun _ hx => p.in_open hx),?_,?_,?_,
    im.homeo.toHomotopyEquiv.simplyConnectedSpace_iff.mp (simple p.pos),
    p.connected.1,p.connected.2,?_⟩
  · obtain ⟨U,o,e⟩ := Morse.restrict_source w.diff (slab_open c)
    exact ⟨w.U ∩ U,w.opened.inter o,e.image.trans (inter_assoc _ _ _)⟩
  · rintro _ ⟨⟨x,hx,rfl⟩,ne⟩
    have h₃ : x 3 = 0 := hx.1 3 le_rfl
    have m : squareSum 0 3 x < 1 :=
      hx.2.lt_of_ne fun e => ne ⟨x,⟨hx.1,e⟩,rfl⟩
    exact ⟨x,⟨three_four hx.1,(rho_lt x).mpr m,
      by rw [h₃]; exact ⟨neg_lt_zero.mpr p.pos,p.pos⟩⟩,w.on_disk hx⟩
  · apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have e : y = x := w.diff.inj (three_four hy.1) hx.1
      ((w.on_disk ⟨hy.1,hy.2.le⟩).trans he)
    subst y
    exact ((rho_lt x).mp hx.2.1).ne hy.2
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨fun e => ?_,hF.zero _⟩
    have z := (p.level hx).mp e
    have t := split x
    rw [fixed hx.1,z,zero_smul,add_zero] at t
    have hd : x ∈ disk 3 := t.symm ▸ proj_disk hx.2.1.le
    exact ⟨x,hd,(w.on_disk hd).symm⟩

end Brunnian.Bicollar
