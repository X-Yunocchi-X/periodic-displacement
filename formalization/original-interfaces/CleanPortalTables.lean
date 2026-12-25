import ClosingTables

/-! Compose automatic donor/closing table lifts into the existing native
finite portal theorem. No switched incidence certificates are supplied. -/
namespace RecurrenceFormal.SignedSewing

open Equiv

variable {D G X : Type*}

/-- All certificates are expressed in the original action on X. The local
lift witness is a genuine old packet matching with checked indexed entries
and exits, not a statement about any new relator or successor. -/
structure CleanPortalTables (p : G → Perm X) (w : D → Nat → Letter G) (n : D → Nat)
    (tg : G) (a b A B : G → Set X) (U : Subgroup (Perm (a tg))) (root : X) where
  donorSep : ∀ g x, x ∈ a g → x ∉ b g
  donorPositive : b tg = ∅
  closeSep : ∀ g x, x ∈ A g → x ∉ B g
  closeTarget : A tg = {root}
  closeSource : B tg = ∅
  donorTable : ∀ d, RawTable p a b (w d) (n d)
  closeTable : ∀ d, ProtectedTable p a b A B (w d) (n d)
  lifts : ∀ h ∈ U,
    ∃ (j : G → Perm X) (jA : ∀ g, Preserves (j g) (a g))
      (jB : ∀ g, Preserves (j g) (b g)),
      (∀ e : a tg, j tg e.val = (h e).val) ∧
      ∀ d, CompatibleTable (localMarking p a b j jA jB donorSep) (w d) (n d) (donorTable d)

theorem CleanPortalTables.certificates [Finite X] {p : G → Perm X}
    {w : D → Nat → Letter G} {n : D → Nat} {tg : G} {a b A B : G → Set X}
    {U : Subgroup (Perm (a tg))} {root : X}
    (T : CleanPortalTables p w n tg a b A B U root) :
    PortalCertificates p w n tg a b U root := by
  classical
  refine ⟨T.donorSep,T.donorPositive,?_⟩
  intro N h pick hU hzero
  choose j jA jB hportal hmatch using fun s => T.lifts (h s) (hU s)
  let j' (g : G) (s : Fin (N+1)) := j s g
  let jA' (g : G) (s : Fin (N+1)) := jA s g
  let jB' (g : G) (s : Fin (N+1)) := jB s g
  let time := finRotate (N+1)
  let donor := sheetMarking p a b j' time jA' jB' T.donorSep
  have donorOK : Incidence donor w n :=
    sheet_incidence_of_clean_tables p a b j' time jA' jB' T.donorSep w n T.donorTable hmatch
  refine ⟨j',jA',jB',hportal,donorOK,?_⟩
  intro R hfix
  let W := chosen pick
  have hf : ∀ x ∉ fiber root W, R x = x := by
    intro x hx
    apply hfix
    rw [selection_is_fiber]
    exact hx
  let σ := fiberRotation root W R hf
  have hσ : Preserves σ W := rotation_preserves root W R hf
  let close := closingMarking donor.update A B W σ hσ T.closeSep
  have closeA : close.highTarget tg = selected root pick := by
    rw [selection_is_fiber]
    change marksOn A W tg = fiber root W
    ext x
    simp [marksOn, fiber, T.closeTarget]
  have closeB : close.highSource tg = ∅ := by
    change marksOn B W tg = ∅
    ext x
    simp [marksOn, T.closeSource]
  have closeR : close.matching tg = R :=
    closing_distinguished donor.update A B tg root W R hf T.closeSep T.closeTarget T.closeSource
  have hreserved : (0 : Fin (N+1)) ∉ W := by
    rintro ⟨e, he⟩
    exact hzero e he
  have hprotect (g : G) (x : X) :
      (x,(0 : Fin (N+1))) ∉ close.highTarget g ∧ (x,(0 : Fin (N+1))) ∉ close.highSource g :=
    ⟨fun h => hreserved h.2, fun h => hreserved h.2⟩
  have hOld : donor.original = (fun g => (p g).prodCongr (Equiv.refl (Fin (N+1)))) := rfl
  have hDA (g : G) (y : X × Fin (N+1)) : y ∈ donor.highTarget g ↔ y.1 ∈ a g := Iff.rfl
  have hDB (g : G) (y : X × Fin (N+1)) : y ∈ donor.highSource g ↔ y.1 ∈ b g := Iff.rfl
  have closeOK : Incidence close w n :=
    incidence_of_raw_tables close w n
      (fun d => (T.closeTable d).closeRaw donor hOld hDA hDB W)
      (fun d => (T.closeTable d).close_compatible donor hOld hDA hDB W σ hσ T.closeSep)
  exact ⟨close,rfl,closeA,closeB,closeR,hprotect,closeOK⟩

/-- From clean finite tables, not postulated switched incidences, obtain a
native action of the same presentation with one distinguished cycle. -/
theorem sew_presented_of_clean_tables [Finite X] {p : G → Perm X}
    {w : D → Nat → Letter G} {n : D → Nat} {tg : G} {a b A B : G → Set X}
    {U : Subgroup (Perm (a tg))} {root : X}
    (T : CleanPortalTables p w n tg a b A B U root) (z : a tg) (lag : Nat)
    (hReach : (p tg ^ lag) root = z.val)
    (hSegment : ∀ j < lag, (p tg ^ j) root ∉ a tg)
    (hold : ∀ d, runPrefix p (w d) (n d) = 1)
    (hTrans : ∀ x y : a tg, ∃ g ∈ Subgroup.closure
      (Portal.moves (ReturnMap.ofSection (p tg) (a tg)) U), g x = y)
    (hCover : ∀ x, ∃ e : a tg, (p tg).SameCycle x e.val) :
    ∃ (k : Nat) (rep : Presented w n →* Perm (X × Fin (k+1))),
      (∀ x y, (rep (generator w n tg)).SameCycle x y) ∧
      ∀ g x, x ∉ a g → x ∉ b g → rep (generator w n g) (x,0) = (p g x,0) :=
  sew_presented p w n tg a b U z root lag hReach hSegment hold hTrans hCover T.certificates

end RecurrenceFormal.SignedSewing

#print axioms RecurrenceFormal.SignedSewing.CleanPortalTables.certificates
#print axioms RecurrenceFormal.SignedSewing.sew_presented_of_clean_tables
