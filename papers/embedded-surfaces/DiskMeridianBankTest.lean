import DiskDetector

/-! A positive based meridian can be recovered from two physical longitude
coordinates without prescribing its whisker separately. -/
noncomputable section
namespace EmbeddedSurfaces.DiskMeridianBankTest
open Alexander Amalgam DiskDetector SeedDiskCentralizer MulAction Function
universe u
variable {A B : Type u} [Group A] [Group B] (a : Marking A) (b : Marking B)

private theorem fix {x c : Disk.Pushout a b} {v : (tree a b).V} (hx : x ∈ stabilizer _ v)
    (nz : x≠1) (zero : (Disk.marking a b).character x=1) (comm : Commute x c) :
    c ∈ stabilizer _ v := by
  change c • v = v
  by_contra hn
  obtain ⟨e,_,le⟩ := (tree a b).exists_src_eq_and_stabilizer_inf_le hn
  have hcv : x ∈ stabilizer _ (c • v) := by
    change x • c • v=c • v
    rw [←mul_smul,comm.eq,mul_smul,mem_stabilizer_iff.mp hx]
  obtain ⟨q,he⟩ := cyclic_stabs a b e
  obtain ⟨w,⟨t,rfl⟩,eqn⟩ := he ▸ le ⟨hcv,hx⟩
  apply nz
  rw [←eqn] at zero ⊢
  change (Disk.marking a b).character (q * (Disk.marking a b).meridian ^ t * q⁻¹)=1 at zero
  rw [map_mul,map_mul,map_inv,mul_inv_cancel_comm,map_zpow,(Disk.marking a b).positive] at zero
  have ht : t=0 := by simpa using congrArg Multiplicative.toAdd zero
  simp only [ht,zpow_zero,map_one]

theorem binary (x : A) (y : B) (nx : x≠1) (ny : y≠1)
    (zx : a.character x=1) (zy : b.character y=1) (c : Disk.Pushout a b)
    (cx : Commute (left (powers a) (powers b) x) c) (cy : Commute (right (powers a) (powers b) y) c)
    (pos : (Disk.marking a b).character c=.ofAdd 1) : c=(Disk.marking a b).meridian := by
  let d := Disk.diagram a b
  let e := dart a b
  let T := tree a b
  have hs := Segment.source_stabilizer (powers a) (powers b) (LeftInverse.injective (character_powers a)) (LeftInverse.injective (character_powers b))
  have ht := Segment.target_stabilizer (powers a) (powers b) (LeftInverse.injective (character_powers a)) (LeftInverse.injective (character_powers b))
  have cs : c ∈ stabilizer _ (T.src e) := by
    apply fix a b (x:=d.i x) (by rw [hs]; exact ⟨x,rfl⟩) _ _ cx
    · exact fun hh => nx ((LeftInverse.injective d.pi_id) (hh.trans d.i.map_one.symm))
    · exact (d.p_character _).symm.trans ((congrArg a.character (d.pi_id x)).trans zx)
  have ct : c ∈ stabilizer _ (T.tgt e) := by
    apply fix a b (x:=d.j y) (by rw [ht]; exact ⟨y,rfl⟩) _ _ cy
    · exact fun hh => ny ((LeftInverse.injective d.qj_id) (hh.trans d.j.map_one.symm))
    · exact (d.q_character _).symm.trans ((congrArg b.character (d.qj_id y)).trans zy)
  have ci : c ∈ (left (powers a) (powers b)).range ⊓ (right (powers a) (powers b)).range := ⟨hs ▸ cs,ht ▸ ct⟩
  have eqn : (left (powers a) (powers b)).range ⊓ (right (powers a) (powers b)).range =
      (Monoid.PushoutI.base (Amalgam.edge (powers a) (powers b))).range :=
    Monoid.PushoutI.inf_of_range_eq_base_range (φ:=Amalgam.edge (powers a) (powers b)) (fun i => by cases i <;> apply Function.LeftInverse.injective (character_powers _)) (by decide : false≠true)
  obtain ⟨n,hn⟩ := eqn ▸ ci
  have hleft : d.i (powers a n)=c :=
    (Monoid.PushoutI.of_apply_eq_base (Amalgam.edge (powers a) (powers b)) false n).trans hn
  have val : n=.ofAdd 1 := (character_powers a n).symm.trans ((congrArg a.character (d.pi_id _)).symm.trans
    ((d.p_character _).trans ((congrArg (Disk.marking a b).character hleft).trans pos)))
  rw [←hleft,val]
  exact (congrArg d.i (zpow_one a.meridian)).trans d.i_meridian

open FiniteDiskAbsence Monoid.PushoutI
variable {I : Type u} {K : I → Type u} [∀ i,Group (K i)] (marks : ∀ i, Marking (K i))

theorem indexed {i j : I} (different : j≠i) (x : K i) (y : K j) (nx : x≠1) (ny : y≠1)
    (zx : (marks i).character x=1) (zy : (marks j).character y=1) (c : Ambient marks)
    (cx : Commute (of (φ:=SeedDiskCentralizer.edge marks) i x) c)
    (cy : Commute (of (φ:=SeedDiskCentralizer.edge marks) j y) c)
    (pos : (marking marks).character c=.ofAdd 1) : c=μ marks := by
  let m := tail marks i
  let k : Tail i := ⟨j,different⟩
  let yr := of (φ:=SeedDiskCentralizer.edge m) k y
  have hi : Injective (of (φ:=SeedDiskCentralizer.edge m) k) :=
    Monoid.PushoutI.of_injective (fun t => LeftInverse.injective (character_powers (m t))) k
  have coordinate : (tailMark marks i).character yr=(marks j).character y := by
    change (marking m).character (of k y) = (m k).character y
    exact lift_of (φ:=SeedDiskCentralizer.edge m) (fun j => (m j).character) (MonoidHom.id (Multiplicative ℤ))
      (fun j => MonoidHom.ext (character_powers (m j))) (i:=k) y
  have null := coordinate.trans zy
  have left := cx.map (splitAt marks i)
  have right := cy.map (splitAt marks i)
  rw [splitAt_here] at left
  rw [splitAt_other marks i different] at right
  apply (splitAt marks i).injective
  rw [splitAt_meridian]
  apply binary (marks i) (tailMark marks i) x yr nx (fun h => ny (hi (h.trans (map_one _).symm)))
    zx null _ left right
  exact (DFunLike.congr_fun (splitAt_character marks i) c).trans pos

end EmbeddedSurfaces.DiskMeridianBankTest
#print axioms EmbeddedSurfaces.DiskMeridianBankTest.binary

#print axioms EmbeddedSurfaces.DiskMeridianBankTest.indexed
