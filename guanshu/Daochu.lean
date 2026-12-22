import HongLouMeng

/-!
# 观书

把全书导出成一张可以直接打开的网页 `_site/stone/index.html`：

    lake build && lake env lean guanshu/Daochu.lean

因果不是手工标的。每件事的前提写在 `律` 里，这里逐条往前找，看是哪一件事使它成立；
又把每件事依次抽去，重走一遍全书，看后面哪些事走不通。
-/

namespace HongLouMeng.«观书»
open Lean Elab Command

instance : Inhabited «世界» := ⟨«混沌»⟩
instance : Inhabited «事» := ⟨.«石通灵»⟩

def «档号» (n : Nat) : String := "H" ++ "".pushn '0' (3 - (toString n).length) ++ toString n
def «档名» (n : Nat) : String := "HongLouMeng/Hui/" ++ «档号» n ++ ".lean"

/-- 一串事走过的每一个世界，头一个是混沌 -/
def «历世» (es : Array «事») : Array «世界» := Id.run do
  let mut ws := #[«混沌»]
  for e in es do ws := ws.push ((«走» ws.back! e).getD ws.back!)
  return ws

/-- 第 `i` 件事的前提，各由前面哪一件事促成。自始就成立的前提不列。 -/
def «溯因» (ws : Array «世界») (es : Array «事») (i : Nat) : Array (Nat × String) := Id.run do
  let mut out := #[]
  for c in («律» es[i]!).«需» do
    let mut j := i
    while j > 0 && c.«成立» ws[j-1]! do j := j - 1
    if j > 0 then out := out.push (j - 1, c.«述»)
  return out

/-- 抽去第 `i` 件事，其余依次重走，走不通的跳过，列出所有走不通的事 -/
def «抽去» (ws : Array «世界») (es : Array «事») (i : Nat) : Array Nat := Id.run do
  let mut w := ws[i]!
  let mut out := #[]
  for j in [i+1:es.size] do
    match «走» w es[j]! with
    | some w' => w := w'
    | none => out := out.push j
  return out

unsafe def «取事» (n : Name) : CommandElabM (List «事») :=
  liftTermElabM <| Meta.evalExpr (List «事») (toTypeExpr (List «事»)) (mkConst n)

def «册».«名» : «册» → String
  | .«正册» => "金陵十二钗正册" | .«副册» => "金陵十二钗副册"
  | .«又副册» => "金陵十二钗又副册" | .«收尾曲» => "《红楼梦》曲·收尾"

/-- 取出源文件里两处记号之间的文字 -/
def «截» (s «始» «末» : String) : String :=
  match s.splitOn «始» with
  | _ :: r :: rs => ((«始».intercalate (r :: rs)).splitOn «末»).headD ""
  | _ => ""

unsafe def «导出» : CommandElabM Unit := do
  let env ← getEnv
  let ns := `HongLouMeng
  let mut «回列» : Array Json := #[]
  -- 楔子与正文各是一串，编号统一
  let mut «楔» : Array «事» := #[]
  let mut «正» : Array «事» := #[]
  let mut «句» : Array (Bool × Nat × Nat × String) := #[]  -- 在楔子？ 本串序号 回 文
  let mut n := 1
  repeat
    let «号» := s!"第{«写数» n}回"
    let nm (s : String) := ns ++ Name.mkSimple «号» ++ Name.mkSimple s
    unless env.contains (nm "事") do break
    let «源» ← IO.FS.readFile («档名» n)
    let «源行» := («源».splitOn "\n").toArray
    let «文» := «截» «源» s!"\n{«号»}　" "\n回终"
    let «全行» := «文».splitOn "\n"
    let «目» := ((«全行».headD "").splitOn "　").filter (· ≠ "")
    let «有楔» := env.contains (nm "楔子")
    if «有楔» then «楔» := «楔» ++ (← «取事» (nm "楔子")).toArray
    let mut «在楔» := «有楔»
    let mut «正序» := «正».size
    let mut «楔序» := 0
    «正» := «正» ++ (← «取事» (nm "事")).toArray
    let mut «行» : Array Json := #[]
    for l in «全行».drop 1 do
      let t := l.trimAscii.toString
      let «去» := String.ofList (t.toList.dropWhile fun c => "　◎◇ ".toList.contains c)
      let «类» := if «去».isEmpty then "空" else match t.toList.head? with
        | some '◎' => "圈" | some '◇' => "段" | _ => if «去».startsWith "『" then "引" else "叙"
      if «类» == "段" && «去» == "正文" then «在楔» := false
      if «类» == "圈" then
        «行» := «行».push (Json.mkObj [("类", «类»), ("文", «去»), ("事", «句».size)])
        «句» := «句».push («在楔», if «在楔» then «楔序» else «正序», n, «去»)
        if «在楔» then «楔序» := «楔序» + 1 else «正序» := «正序» + 1
      else «行» := «行».push (Json.mkObj [("类", «类»), ("文", «去»)])
    -- 本回定理：文档注释是给人读的话，源码附后
    let mut «证» : Array (Nat × Json) := #[]
    for (m, c) in env.header.moduleNames.zip env.header.moduleData do
      unless m == .str (ns ++ `Hui) («档号» n) do continue
      for c in c.constNames do
        let some «说» ← findDocString? env c | continue
        let some «界» ← findDeclarationRanges? c | continue
        unless (env.find? c).any (· matches .thmInfo _) do continue
        let «起» := «界».range.pos.line
        let «码» := («源行».extract («起» - 1) «界».range.endPos.line).toList
        -- 去掉注释，只留定理本身；书名号是给编译器看的，也去掉
        let «码» := ("\n".intercalate («码».dropWhile fun l => !l.startsWith "theorem"))
        let «码» := («码».replace "«" "").replace "»" ""
        «证» := «证».push («起», Json.mkObj [("名", c.getString!), ("说", «说».trimAscii.toString), ("码", «码»)])
    let «证列» := («证».qsort (·.1 < ·.1)).map (·.2)
    let «校» := «截» («截» «源» "/-!" "-/") "## 校记" "\n-/"
    «回列» := «回列».push (Json.mkObj [("号", «号»), ("目", toJson «目»), ("行", toJson «行»), ("证", toJson «证列»),
      ("校", «校».trimAscii.toString), ("档", («档名» n))])
    n := n + 1
  -- 因果
  let «楔世» := «历世» «楔»
  let «正世» := «历世» «正»
  let «编» («在楔» : Bool) (k : Nat) : Nat := («句».findIdx? fun (z, i, _, _) => z == «在楔» && i == k).getD 0
  let mut «事列» : Array Json := #[]
  for («在楔», k, «回», «文») in «句» do
    let (ws, es) := if «在楔» then («楔世», «楔») else («正世», «正»)
    unless «识句» («净句» «文») == es[k]? do throwError "圈句与事对不上：{«文»}"
    let «因» := («溯因» ws es k).map fun (j, «述») => Json.mkObj [("事", «编» «在楔» j), ("述", «述»)]
    «事列» := «事列».push (Json.mkObj [("文", «净句» «文»), ("回", «回»), ("因", toJson «因»),
      ("牵", toJson ((«抽去» ws es k).map («编» «在楔»)))])
  -- 世系
  let «终» := «正世».back!
  let «终实» := «终».«实».reverse
  let «亲» := «终实».filterMap fun | .«亲子» p q => some (toJson #[«称» p, «称» q]) | _ => none
  let «婚» := «终实».filterMap fun | .«夫妻» p q => some (toJson #[«称» p, «称» q]) | _ => none
  let «亡» := «终实».filterMap fun | .«亡故» p => some (toJson («称» p)) | _ => none
  let «女» := («人名».map (·.2)).eraseDups.filterMap fun p => if p.«是女» then some (toJson («称» p)) else none
  let «判» := «判词总账».map fun p => Json.mkObj [("册", «册».«名» p.«册»), ("人", toJson (p.«人».map «称»)), ("画", p.«画»),
    ("词", toJson p.«词»), ("解", p.«解»), ("命", toJson (p.«命».map (·.«说»))), ("应", p.«应验» «终»)]
  let «数据» := Json.mkObj [("回", toJson «回列»), ("事", toJson «事列»), ("亲", toJson «亲»), ("婚", toJson «婚»),
    ("亡", toJson «亡»), ("女", toJson «女»), ("判", toJson «判»)]
  let «页» ← IO.FS.readFile "guanshu/page.html"
  IO.FS.createDirAll "_site/stone"
  IO.FS.writeFile "_site/stone/index.html" («页».replace "/*全书数据*/null" («数据».compress.replace "</" "<\\/"))
  -- 上一层暂时只有这一本书，直接转过去
  IO.FS.writeFile "_site/index.html" <| "<!DOCTYPE html><html lang=\"zh-Hans\"><meta charset=\"utf-8\">" ++
    "<title>石头记 · 观书</title><meta http-equiv=\"refresh\" content=\"0;url=stone/\">" ++
    "<a href=\"stone/\">石头记 · 观书</a></html>\n"
  logInfo s!"{«回列».size} 回，{«句».size} 圈句，已写入 _site/stone/index.html"

#eval unsafe «导出»

end HongLouMeng.«观书»
