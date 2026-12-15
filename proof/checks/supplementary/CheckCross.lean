module

public import OAI.NumberTheory.Transcendence.Geo.Betti.CoeffH
public import OAI.NumberTheory.Transcendence.Deep.Artin.BETOps
public import OAI.NumberTheory.Transcendence.Geo.Betti.ZigCup
public import OAI.NumberTheory.Transcendence.Geo.Betti.CrossS
public import OAI.NumberTheory.Transcendence.Deep.Et.Cup

public meta import Lean.Replay
open Lean

run_cmd do
  let nm := `OAI.NumberTheory.Transcendence.Deep.Artin.Cross
  let base ← getEnv
  let fn ← findOLean nm
  let files := #[fn, OLeanLevel.server.adjustFileName fn, OLeanLevel.private.adjustFileName fn]
  let parts ← readModuleDataParts files
  if h : parts.size = 0 then throwError "No module data" else
    for (md, _) in parts do
      IO.println s!"part {md.constNames.size} names {md.constants.size} constants"
    let md := parts[parts.size-1].1
    if base.header.moduleNames.contains nm then throwError "Base contains target"
    if parts.size != 3 then throwError "Missing module level"
    if md.constants.size == 0 then throwError "No constants"
    let mut items : Std.HashMap Name ConstantInfo := {}
    for ci in md.constants do
      let n := ci.name
      if ci.isUnsafe || ci.isPartial then throwError s!"Unsafe {n}"
      if ci matches .axiomInfo _ then throwError s!"Axiom {n}"
      if base.contains n then throwError s!"Constant imported {n}"
      if items.contains n then throwError s!"Duplicate {n}"
      items := items.insert n ci
    for (data, _) in parts do
      for n in data.constNames do
        unless items.contains n do throwError s!"Skipped {n}"
    IO.println s!"replaying {items.size} constants"
    let mut checked := base.toKernelEnv
    let mut pending := items
    while !pending.isEmpty do
      let before := pending.size
      for (n, ci) in pending do
        if ci.getUsedConstantsAsSet.toList.any (fun d => pending.contains d) then continue
        IO.println s!"{n}"
        checked ← checked.replay (({} : Std.HashMap Name ConstantInfo).insert n ci)
        pending := pending.erase n
      if before == pending.size then throwError "Cyclic dependency"
    for (n, ci) in items do
      let some c := checked.find? n | throwError s!"Missing {n}"
      if c.type != ci.type then throwError s!"Type mismatch {n}"
    IO.println s!"VERIFIED {nm} {items.size}"
