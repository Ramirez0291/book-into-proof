import HongLouMeng.Taixu

/-!
# 说法表

圈句（以 `◎` 开头的句子）能写成哪些样子，都登记在此。
`甲` `乙` 代人，`丁` `戊` 代地，`数` 代汉字数目。同一件事可以有好几种说法。
-/

namespace HongLouMeng

def «人名» : List (String × «人») := [
  ("女娲", .«女娲»), ("女娲氏", .«女娲»), ("石头", .«石头»), ("那石头", .«石头»),
  ("茫茫大士", .«茫茫大士»), ("那僧", .«茫茫大士»), ("癞头和尚", .«茫茫大士»),
  ("渺渺真人", .«渺渺真人»), ("那道", .«渺渺真人»), ("跛足道人", .«渺渺真人»),
  ("空空道人", .«空空道人»), ("曹雪芹", .«曹雪芹»),
  ("神瑛侍者", .«神瑛侍者»), ("绛珠仙草", .«绛珠仙草»), ("绛珠仙子", .«绛珠仙草»),
  ("甄士隐", .«甄士隐»), ("士隐", .«甄士隐»), ("封氏", .«封氏»), ("英莲", .«英莲»),
  ("娇杏", .«娇杏»), ("甄家丫鬟", .«娇杏»), ("那丫鬟", .«娇杏»), ("霍启", .«霍启»), ("封肃", .«封肃»),
  ("贾雨村", .«贾雨村»), ("雨村", .«贾雨村»)]

def «地名» : List (String × «地») := [
  ("大荒山", .«大荒山»), ("青埂峰", .«青埂峰»), ("青埂峰下", .«青埂峰»), ("红尘", .«红尘»),
  ("仁清巷", .«仁清巷»), ("甄家", .«仁清巷»), ("葫芦庙", .«葫芦庙»), ("京城", .«京城»), ("大如州", .«大如州»)]

/-- 句中空位所填 -/
structure «填» where
  «甲» : Option «人» := none
  «乙» : Option «人» := none
  «丁» : Option «地» := none
  «戊» : Option «地» := none
  «数» : Option Nat := none

structure «说法» where
  «样» : String
  «作» : «填» → Option «事»

def «说法表» : List «说法» := [
  ⟨"女娲炼成顽石数块", fun t => return .«炼石» (← t.«数»)⟩,
  ⟨"女娲补天用去数块", fun t => return .«补天» (← t.«数»)⟩,
  ⟨"剩下的数块弃在青埂峰下", fun t => return .«弃石» (← t.«数»)⟩,
  ⟨"石头通了灵性", fun _ => some .«石通灵»⟩,
  ⟨"甲把石头变作一块美玉", fun t => return .«石化玉» (← t.«甲»)⟩,
  ⟨"甲带着石头入了红尘", fun t => return .«携石入红尘» (← t.«甲»)⟩,
  ⟨"石头回到青埂峰下", fun _ => some .«石归来»⟩,
  ⟨"甲抄下了石头记", fun t => return .«抄录» (← t.«甲»)⟩,
  ⟨"甲披阅石头记", fun t => return .«披阅» (← t.«甲»)⟩,
  ⟨"甲来到丁", fun t => return .«至» (← t.«甲») (← t.«丁»)⟩,
  ⟨"甲回到丁", fun t => return .«至» (← t.«甲») (← t.«丁»)⟩,
  ⟨"甲投奔到丁", fun t => return .«至» (← t.«甲») (← t.«丁»)⟩,
  ⟨"甲住在丁", fun t => return .«居» (← t.«甲») (← t.«丁»)⟩,
  ⟨"甲寄居在丁", fun t => return .«居» (← t.«甲») (← t.«丁»)⟩,
  ⟨"甲有个女儿叫乙", fun t => return .«生女» (← t.«甲») (← t.«乙»)⟩,
  ⟨"甲日日以甘露灌溉乙", fun t => return .«灌溉» (← t.«甲») (← t.«乙»)⟩,
  ⟨"甲许下把一生眼泪还给乙", fun t => return .«许还泪» (← t.«甲») (← t.«乙»)⟩,
  ⟨"甲入了梦", fun t => return .«入梦» (← t.«甲»)⟩,
  ⟨"甲在梦中遇见乙", fun t => return .«梦见» (← t.«甲») (← t.«乙»)⟩,
  ⟨"甲在梦中见到通灵宝玉", fun t => return .«梦中见玉» (← t.«甲»)⟩,
  ⟨"甲醒了", fun t => return .«梦醒» (← t.«甲»)⟩,
  ⟨"甲对着乙念出谶语", fun t => return .«说谶» (← t.«甲») (← t.«乙»)⟩,
  ⟨"甲结识了乙", fun t => return .«结识» (← t.«甲») (← t.«乙»)⟩,
  ⟨"甲回头看了乙", fun t => return .«回头看» (← t.«甲») (← t.«乙»)⟩,
  ⟨"甲把乙认作知己", fun t => return .«引为知己» (← t.«甲») (← t.«乙»)⟩,
  ⟨"甲赠给乙数两银子", fun t => return .«赠银» (← t.«甲») (← t.«乙») (← t.«数»)⟩,
  ⟨"甲进京赶考", fun t => return .«进京赶考» (← t.«甲»)⟩,
  ⟨"到了中秋", fun _ => some (.«到节令» 8 15)⟩,
  ⟨"到了元宵", fun _ => some (.«到节令» 1 15)⟩,
  ⟨"到了三月十五", fun _ => some (.«到节令» 3 15)⟩,
  ⟨"甲抱着乙去看花灯", fun t => return .«看灯» (← t.«甲») (← t.«乙»)⟩,
  ⟨"甲丢了乙", fun t => return .«丢失» (← t.«甲») (← t.«乙»)⟩,
  ⟨"甲逃走了", fun t => return .«逃走» (← t.«甲»)⟩,
  ⟨"丁起了火", fun t => return .«起火» (← t.«丁»)⟩,
  ⟨"火从丁烧到戊", fun t => return .«延烧» (← t.«丁») (← t.«戊»)⟩,
  ⟨"甲对着乙唱起好了歌", fun t => return .«唱好了歌» (← t.«甲») (← t.«乙»)⟩,
  ⟨"甲解了好了歌", fun t => return .«解好了歌» (← t.«甲»)⟩,
  ⟨"甲随着乙飘然而去", fun t => return .«随去» (← t.«甲») (← t.«乙»)⟩]

/-! ## 汉字数目 -/

def «数字» : List (Char × Nat) :=
  [('一', 1), ('二', 2), ('两', 2), ('三', 3), ('四', 4), ('五', 5), ('六', 6), ('七', 7), ('八', 8), ('九', 9)]
def «数位» : List (Char × Nat) := [('十', 10), ('百', 100), ('千', 1000)]

/-- 读汉字数目，如「三万六千五百零一」。读不通则为 `none`。 -/
def «读数» (s : List Char) : Option Nat := go s 0 0 none
where
  go : List Char → Nat → Nat → Option Nat → Option Nat
    | [], «万», «段», «字» => if s.isEmpty then none else some («万» + «段» + «字».getD 0)
    | c :: cs, «万», «段», «字» =>
      if let some d := «数字».lookup c then
        if «字».isSome then none else go cs «万» «段» (some d)
      else if let some u := «数位».lookup c then
        if «字».isNone && (c != '十' || «段» != 0) then none else go cs «万» («段» + «字».getD 1 * u) none
      else if c == '万' then
        if «万» != 0 || «段» + «字».getD 0 == 0 then none else go cs ((«段» + «字».getD 0) * 10000) 0 none
      else if c == '零' && «字».isNone then go cs «万» «段» none
      else none

/-- 写回数，够用到九百九十九 -/
def «写数» (n : Nat) : String :=
  let «字» (d : Nat) : String := ["", "一", "二", "三", "四", "五", "六", "七", "八", "九"].getD d ""
  let «百» := n / 100; let «十» := n / 10 % 10; let «个» := n % 10
  (if «百» = 0 then "" else «字» «百» ++ "百") ++
  (if «十» = 0 then (if «百» ≠ 0 && «个» ≠ 0 then "零" else "")
   else (if «十» = 1 && «百» = 0 then "" else «字» «十») ++ "十") ++ «字» «个»

/-! ## 识句 -/

private def «去头» {α} («表» : List (String × α)) (s : List Char) : List (α × List Char) :=
  «表».filterMap fun (n, a) => if n.toList.isPrefixOf s then some (a, s.drop n.length) else none

partial def «对样» («样» s : List Char) (t : «填») : List «填» :=
  match «样», s with
  | [], [] => [t]
  | '甲' :: ps, _ => («去头» «人名» s).flatMap fun (p, r) => «对样» ps r { t with «甲» := some p }
  | '乙' :: ps, _ => («去头» «人名» s).flatMap fun (p, r) => «对样» ps r { t with «乙» := some p }
  | '丁' :: ps, _ => («去头» «地名» s).flatMap fun (d, r) => «对样» ps r { t with «丁» := some d }
  | '戊' :: ps, _ => («去头» «地名» s).flatMap fun (d, r) => «对样» ps r { t with «戊» := some d }
  | '数' :: ps, _ => (List.range s.length).flatMap fun i =>
      match «读数» (s.take (i + 1)) with
      | some n => «对样» ps (s.drop (i + 1)) { t with «数» := some n }
      | none => []
  | p :: ps, c :: cs => if p == c then «对样» ps cs t else []
  | _, _ => []

/-- 把一句话认作一件事 -/
def «识句» (s : String) : Option «事» :=
  «说法表».findSome? fun f => («对样» f.«样».toList s.toList {}).findSome? f.«作»

/-- 认不出时，荐两种最相近的说法 -/
def «荐说法» (s : String) : List String :=
  let «去名» (s : String) := («人名».map (·.1) ++ «地名».map (·.1)).foldl (fun t n => t.replace n "") s
  let b := («去名» s).toList
  let «分» (f : «说法») := (f.«样».toList.filter fun c => !"甲乙丁戊数".toList.contains c && b.contains c).length
  ((«说法表».filter («分» · > 0)).toArray.qsort (fun x y => «分» x > «分» y)).toList.take 2 |>.map (·.«样»)

/-! ## 走不通时怎么说 -/

def «称» (p : «人») : String := ((«人名».find? (·.2 == p)).map (·.1)).getD "此人"
def «称地» (d : «地») : String := ((«地名».find? (·.2 == d)).map (·.1)).getD "那里"

def «事实».«说» : «事实» → String
  | .«通灵» p => s!"{«称» p}已通灵性"
  | .«化玉» p => s!"{«称» p}已化为玉"
  | .«身上有字» p => s!"{«称» p}身上有字"
  | .«抄得石头记» p => s!"{«称» p}抄得石头记"
  | .«披阅石头记» p => s!"{«称» p}披阅过石头记"
  | .«相识» p q => s!"{«称» p}认识{«称» q}"
  | .«父女» p q => s!"{«称» q}是{«称» p}之女"
  | .«有恩» p q => s!"{«称» p}有恩于{«称» q}"
  | .«泪债» p q => s!"{«称» p}欠{«称» q}一世眼泪"
  | .«在梦中» p => s!"{«称» p}在梦中"
  | .«见过通灵玉» p => s!"{«称» p}见过通灵宝玉"
  | .«有谶» p => s!"{«称» p}有谶在身"
  | .«回顾» p q => s!"{«称» p}回头看过{«称» q}"
  | .«认作知己» p q => s!"{«称» p}把{«称» q}认作知己"
  | .«走失» p => s!"{«称» p}已走失"
  | .«焚毁» d => s!"{«称地» d}已焚毁"
  | .«听过好了歌» p => s!"{«称» p}听过好了歌"
  | .«彻悟» p => s!"{«称» p}已彻悟"

def «条件».«说» : «条件» → String
  | .«有» f => s!"须得{f.«说»}"
  | .«无» f => s!"不可{f.«说»}"
  | .«在» p d => s!"{«称» p}须在{«称地» d}"
  | .«同处» p q => s!"{«称» p}与{«称» q}须在一处"
  | .«尚未出场» p => s!"{«称» p}早已出场"
  | .«至少有» .«顽石» n => s!"顽石须有{n}块"
  | .«至少有» (.«银两» p) n => s!"{«称» p}身边至少要有{n}两银子"
  | .«恰好剩» .«顽石» n => s!"顽石须恰好剩{n}块"
  | .«恰好剩» (.«银两» p) n => s!"{«称» p}须恰好剩{n}两银子"
  | .«正当» m d => s!"须在{m}月{d}日"

/-- 一件事走不通的缘故 -/
def «缘故» (w : «世界») (e : «事») : String :=
  "；".intercalate (((«律» e).«需».filter fun c => !c.«成立» w).map (·.«说»))

end HongLouMeng
