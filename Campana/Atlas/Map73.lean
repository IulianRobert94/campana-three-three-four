/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Atlas.Cert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Algebraic input for orders 7, 2 and 3. All checks use kernel reduction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

set_option linter.style.longLine false

def map73Front : Chart where
  i := 1
  o := 0
  a := (Six.ofInt (-1728))
  b := (Six.ofInt (1))
  c := (Six.ofInt (1))
  e := (Six.ofInt (3456))
  F := [(Six.ofInt (1)),
   (Six.ofInt (5)),
   (Six.ofInt (-8)),
   (Six.ofInt (1))]
  G := [(Six.ofInt (1)),
   (Six.ofInt (-236)),
   (Six.ofInt (1666)),
   (Six.ofInt (-3360)),
   (Six.ofInt (3395)),
   (Six.ofInt (-1736)),
   (Six.ofInt (42)),
   (Six.ofInt (228)),
   (Six.ofInt (1))]
  H := [(Six.ofInt (1))]
  Q := [(Six.ofInt (1)),
   (Six.ofInt (510)),
   (Six.ofInt (-14631)),
   (Six.ofInt (80090)),
   (Six.ofInt (-218058)),
   (Six.ofInt (316290)),
   (Six.ofInt (-253239)),
   (Six.ofInt (131562)),
   (Six.ofInt (-70998)),
   (Six.ofInt (37950)),
   (Six.ofInt (-8955)),
   (Six.ofInt (-522)),
   (Six.ofInt (1))]
  A := [(Six.ofInt (0)),
   (Six.ofInt (1728)),
   (Six.ofInt (58752)),
   (Six.ofInt (749952)),
   (Six.ofInt (3858624)),
   (Six.ofInt (-471744)),
   (Six.ofInt (-70701120)),
   (Six.ofInt (-86292864)),
   (Six.ofInt (737888832)),
   (Six.ofInt (504273600)),
   (Six.ofInt (-5589803520)),
   (Six.ofInt (4591048896)),
   (Six.ofInt (17438488704)),
   (Six.ofInt (-51486333696)),
   (Six.ofInt (66974862528)),
   (Six.ofInt (-52440637248)),
   (Six.ofInt (26759619648)),
   (Six.ofInt (-9169324416)),
   (Six.ofInt (2138826816)),
   (Six.ofInt (-339970176)),
   (Six.ofInt (36239616)),
   (Six.ofInt (-2479680)),
   (Six.ofInt (98496)),
   (Six.ofInt (-1728))]
  B := [(Six.ofInt (1)),
   (Six.ofInt (1020)),
   (Six.ofInt (230838)),
   (Six.ofInt (-14763440)),
   (Six.ofInt (295321845)),
   (Six.ofInt (-2565380160)),
   (Six.ofInt (13117330618)),
   (Six.ofInt (-44441849076)),
   (Six.ofInt (105756954426)),
   (Six.ofInt (-182425061964)),
   (Six.ofInt (233670779550)),
   (Six.ofInt (-230062307496)),
   (Six.ofInt (184657184621)),
   (Six.ofInt (-129514911792)),
   (Six.ofInt (81095671446)),
   (Six.ofInt (-43339059020)),
   (Six.ofInt (19231139418)),
   (Six.ofInt (-7480009524)),
   (Six.ofInt (2573919474)),
   (Six.ofInt (-605299464)),
   (Six.ofInt (40430229)),
   (Six.ofInt (9424920)),
   (Six.ofInt (254574)),
   (Six.ofInt (-1044)),
   (Six.ofInt (1))]
  C := [(Six.ofInt (1)),
   (Six.ofInt (-708)),
   (Six.ofInt (172086)),
   (Six.ofInt (-15513392)),
   (Six.ofInt (291463221)),
   (Six.ofInt (-2564908416)),
   (Six.ofInt (13188031738)),
   (Six.ofInt (-44355556212)),
   (Six.ofInt (105019065594)),
   (Six.ofInt (-182929335564)),
   (Six.ofInt (239260583070)),
   (Six.ofInt (-234653356392)),
   (Six.ofInt (167218695917)),
   (Six.ofInt (-78028578096)),
   (Six.ofInt (14120808918)),
   (Six.ofInt (9101578228)),
   (Six.ofInt (-7528480230)),
   (Six.ofInt (1689314892)),
   (Six.ofInt (435092658)),
   (Six.ofInt (-265329288)),
   (Six.ofInt (4190613)),
   (Six.ofInt (11904600)),
   (Six.ofInt (156078)),
   (Six.ofInt (684)),
   (Six.ofInt (1))]
  U := [(Six.ofInt (421810193365917260223666847752403992)),
   (Six.ofInt (-107527833117836426905210420605428776704)),
   (Six.ofInt (9793962899768407532142904060444073325288)),
   (Six.ofInt (-191618961928707724639125408582245938819572)),
   (Six.ofInt (1774341974049823669946105433694836788913120)),
   (Six.ofInt (-9664993147501442484648170978701900246505592)),
   (Six.ofInt (34501788568935310226815404708423144063511236)),
   (Six.ofInt (-86456662098867451425981838148239047753262284)),
   (Six.ofInt (158876090463219843397069974613465766528017164)),
   (Six.ofInt (-218872481962819964076491849072989305200809356)),
   (Six.ofInt (226293960101960710901666880638442321999121836)),
   (Six.ofInt (-170995545988288122213531306765786865155977112)),
   (Six.ofInt (86423396020259635606875678115702741036287060)),
   (Six.ofInt (-19770539419824460750146805543666216076493012)),
   (Six.ofInt (-7834880432678627593218478545263946887110320)),
   (Six.ofInt (8226143020562168482426647880418143592895132)),
   (Six.ofInt (-2224039745933772665079156436604039346253584)),
   (Six.ofInt (-387727581316345457319949053531663246513144)),
   (Six.ofInt (320978968354842127955338753503015030150156)),
   (Six.ofInt (-12746560141408876746215034570763853552808)),
   (Six.ofInt (-14953629248737210877259585767871020742108)),
   (Six.ofInt (-195198999586689111818105727176508029364)),
   (Six.ofInt (-854197128989584133542455346415264208)),
   (Six.ofInt (-1247915054721409126438223200899792))]
  V := [(Six.ofInt (1079834337912520632317316273025143552)),
   (Six.ofInt (35634697105759582014163608385647536640)),
   (Six.ofInt (430896823850733352612878744265289458176)),
   (Six.ofInt (1905806646131217239680184862542628813312)),
   (Six.ofInt (-3204502753460338286480935491228304077312)),
   (Six.ofInt (-46787676102119725999179022699960790702592)),
   (Six.ofInt (-12467711237053008304607910346913737651200)),
   (Six.ofInt (556215303443578167215606723263983322321920)),
   (Six.ofInt (-49582120471154324181265089277223282580480)),
   (Six.ofInt (-4171006209218103279530985179120996881373184)),
   (Six.ofInt (5672772383525777788245724979009798066456064)),
   (Six.ofInt (10837685132892788454319991866767334900302336)),
   (Six.ofInt (-43088315375184343059678380396201518863185664)),
   (Six.ofInt (63002032209668234021970112047930518999889408)),
   (Six.ofInt (-53336743588681903432891086424958330574276096)),
   (Six.ofInt (28821411043573642747847237202630594274847232)),
   (Six.ofInt (-10300348574738220921769004546255079523064832)),
   (Six.ofInt (2478296389453637538684479121669784685239296)),
   (Six.ofInt (-403153464246729056104482029509551203033088)),
   (Six.ofInt (43738861838556827188006903069445995448832)),
   (Six.ofInt (-3034121230095467795392259628699655843584)),
   (Six.ofInt (121837697093917490368207182540160315392)),
   (Six.ofInt (-2156397214558594970485249691154840576))]
  invJ := ⟨0, -179972389652086772052886045504190592, 0, 0, 0, 0⟩
  invA := (Six.ofInt (-624904130736412402961409880222884))
  invB := (Six.ofInt (1079834337912520632317316273025143552))
  invC := (Six.ofInt (1079834337912520632317316273025143552))
  invE := (Six.ofInt (312452065368206201480704940111442))
  invF := (Six.ofInt (-1079834337912520632317316273025143552))

def map73Back : Chart where
  i := 1
  o := 0
  a := (Six.ofInt (1728))
  b := (Six.ofInt (1))
  c := (Six.ofInt (1))
  e := (Six.ofInt (-3456))
  F := [(Six.ofInt (1)),
   (Six.ofInt (-8)),
   (Six.ofInt (5)),
   (Six.ofInt (1))]
  G := [(Six.ofInt (1)),
   (Six.ofInt (228)),
   (Six.ofInt (42)),
   (Six.ofInt (-1736)),
   (Six.ofInt (3395)),
   (Six.ofInt (-3360)),
   (Six.ofInt (1666)),
   (Six.ofInt (-236)),
   (Six.ofInt (1))]
  H := [(Six.ofInt (1))]
  Q := [(Six.ofInt (1)),
   (Six.ofInt (-522)),
   (Six.ofInt (-8955)),
   (Six.ofInt (37950)),
   (Six.ofInt (-70998)),
   (Six.ofInt (131562)),
   (Six.ofInt (-253239)),
   (Six.ofInt (316290)),
   (Six.ofInt (-218058)),
   (Six.ofInt (80090)),
   (Six.ofInt (-14631)),
   (Six.ofInt (510)),
   (Six.ofInt (1))]
  A := [(Six.ofInt (0)),
   (Six.ofInt (-1728)),
   (Six.ofInt (98496)),
   (Six.ofInt (-2479680)),
   (Six.ofInt (36239616)),
   (Six.ofInt (-339970176)),
   (Six.ofInt (2138826816)),
   (Six.ofInt (-9169324416)),
   (Six.ofInt (26759619648)),
   (Six.ofInt (-52440637248)),
   (Six.ofInt (66974862528)),
   (Six.ofInt (-51486333696)),
   (Six.ofInt (17438488704)),
   (Six.ofInt (4591048896)),
   (Six.ofInt (-5589803520)),
   (Six.ofInt (504273600)),
   (Six.ofInt (737888832)),
   (Six.ofInt (-86292864)),
   (Six.ofInt (-70701120)),
   (Six.ofInt (-471744)),
   (Six.ofInt (3858624)),
   (Six.ofInt (749952)),
   (Six.ofInt (58752)),
   (Six.ofInt (1728))]
  B := [(Six.ofInt (1)),
   (Six.ofInt (-1044)),
   (Six.ofInt (254574)),
   (Six.ofInt (9424920)),
   (Six.ofInt (40430229)),
   (Six.ofInt (-605299464)),
   (Six.ofInt (2573919474)),
   (Six.ofInt (-7480009524)),
   (Six.ofInt (19231139418)),
   (Six.ofInt (-43339059020)),
   (Six.ofInt (81095671446)),
   (Six.ofInt (-129514911792)),
   (Six.ofInt (184657184621)),
   (Six.ofInt (-230062307496)),
   (Six.ofInt (233670779550)),
   (Six.ofInt (-182425061964)),
   (Six.ofInt (105756954426)),
   (Six.ofInt (-44441849076)),
   (Six.ofInt (13117330618)),
   (Six.ofInt (-2565380160)),
   (Six.ofInt (295321845)),
   (Six.ofInt (-14763440)),
   (Six.ofInt (230838)),
   (Six.ofInt (1020)),
   (Six.ofInt (1))]
  C := [(Six.ofInt (1)),
   (Six.ofInt (684)),
   (Six.ofInt (156078)),
   (Six.ofInt (11904600)),
   (Six.ofInt (4190613)),
   (Six.ofInt (-265329288)),
   (Six.ofInt (435092658)),
   (Six.ofInt (1689314892)),
   (Six.ofInt (-7528480230)),
   (Six.ofInt (9101578228)),
   (Six.ofInt (14120808918)),
   (Six.ofInt (-78028578096)),
   (Six.ofInt (167218695917)),
   (Six.ofInt (-234653356392)),
   (Six.ofInt (239260583070)),
   (Six.ofInt (-182929335564)),
   (Six.ofInt (105019065594)),
   (Six.ofInt (-44355556212)),
   (Six.ofInt (13188031738)),
   (Six.ofInt (-2564908416)),
   (Six.ofInt (291463221)),
   (Six.ofInt (-15513392)),
   (Six.ofInt (172086)),
   (Six.ofInt (-708)),
   (Six.ofInt (1))]
  U := [(Six.ofInt (391225507137681012712632044585616024)),
   (Six.ofInt (95997064501430842941236190038705535528)),
   (Six.ofInt (7320641935749702662775130057934750355600)),
   (Six.ofInt (-4906552722680689437923844497945835916428)),
   (Six.ofInt (-175527792558888460722120195170174949357564)),
   (Six.ofInt (426641440573193244344377416042173702050800)),
   (Six.ofInt (936992269189872617363296940056046634579108)),
   (Six.ofInt (-5863701469151993613003338178291790817805672)),
   (Six.ofInt (9202741336329038252847274398976364017467120)),
   (Six.ofInt (6650091024773713860423057716213335467439860)),
   (Six.ofInt (-59611653886576426052515137800691305783666064)),
   (Six.ofInt (141991743436130435537251871468748241084741332)),
   (Six.ofInt (-212940944953565905169186942263274271716447052)),
   (Six.ofInt (229012324687621677235567466556396640280858592)),
   (Six.ofInt (-183578193842534309037032508719129488980994044)),
   (Six.ofInt (110155909355333161925321569383521027331860676)),
   (Six.ofInt (-48543521545263695043596369483648391500374260)),
   (Six.ofInt (15027791691672700482693706533012336662043660)),
   (Six.ofInt (-3028300344134528244252707397013262542190364)),
   (Six.ofInt (354137448895811325416678944335174429099888)),
   (Six.ofInt (-19252337834416187775851035316888408922432)),
   (Six.ofInt (214307058933304479265028615267471489316)),
   (Six.ofInt (-882899175248176543450534480035959424)),
   (Six.ofInt (1247915054721409126438223200899792))]
  V := [(Six.ofInt (1079834337912520632317316273025143552)),
   (Six.ofInt (-62569010798251322537616157705253700096)),
   (Six.ofInt (1607599500732976939220093132553505049088)),
   (Six.ofInt (-24091384863560678346527949824165849628672)),
   (Six.ofInt (233138052272290498075605647464125377518080)),
   (Six.ofInt (-1524654831225444245235585932948732733700608)),
   (Six.ofInt (6860676950143959069071099869199224719439872)),
   (Six.ofInt (-21262538647236344615086524175932243671158272)),
   (Six.ofInt (44817966093611624526034428575097450603562752)),
   (Six.ofInt (-62367453108717927773064713444233389854108160)),
   (Six.ofInt (53300401181315326678994819347315794292247040)),
   (Six.ofInt (-21818083659661182069384168883146345944616960)),
   (Six.ofInt (-2917949114589207755927107526126111368200960)),
   (Six.ofInt (6295055550468146768326422454730990512413696)),
   (Six.ofInt (-994779809161379542688932924733421853378560)),
   (Six.ofInt (-825369111516690637022110073690419807339008)),
   (Six.ofInt (149229810767362293354413202716849227709184)),
   (Six.ofInt (85606742044191168893231539208491493399040)),
   (Six.ofInt (-2328031521874080676264249355396339128320)),
   (Six.ofInt (-5321501915949908002937934304508090322432)),
   (Six.ofInt (-973657347686235935842001474013057393408)),
   (Six.ofInt (-74396958373628401017531689334753822720)),
   (Six.ofInt (-2156397214558594970485249691154840576))]
  invJ := ⟨0, -179972389652086772052886045504190592, 0, 0, 0, 0⟩
  invA := (Six.ofInt (624904130736412402961409880222884))
  invB := (Six.ofInt (1079834337912520632317316273025143552))
  invC := (Six.ofInt (1079834337912520632317316273025143552))
  invE := (Six.ofInt (-312452065368206201480704940111442))
  invF := (Six.ofInt (-1079834337912520632317316273025143552))

def map73 : Cover where
  s := ⟨(Six.ofInt (-1)),
    1079834337912520632317316273025143552, 7, 3, 1, 24, 150, 120⟩
  front := map73Front
  back := map73Back
  test := 2
  invTop := (Six.ofInt (1079834337912520632317316273025143552))
  invTest := (Six.ofInt (191581231380566414401))

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.style.longLine false

theorem map73_good : Good map73 := by
  constructor
  · constructor <;> decide +kernel
  · constructor <;> first | decide +kernel | unfold Spec.divBy; decide +kernel
  · constructor <;> first | decide +kernel | unfold Spec.divBy; decide +kernel
  all_goals first | decide +kernel | unfold Spec.divBy; decide +kernel

end Atlas
