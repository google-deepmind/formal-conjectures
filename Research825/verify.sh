#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
tmpdir=$(mktemp -d)
trap 'rm -rf "$tmpdir"' EXIT
lean --version
lake build
(cd Research/work-algebra/proof && sha256sum -c SHA256SUMS && python3 recheck.py)
(cd Research/work-green && python3 small_cases.py > "$tmpdir/green" && cmp witnesses.json "$tmpdir/green")
(cd Research/work-group && python3 checks.py > "$tmpdir/group" && cmp checks.txt "$tmpdir/group")
(cd Research/work-wall && python3 verify.py && python3 Eleven.py && python3 diameter.py && python3 triangle_bound.py)
(cd Research/work-finite && python3 check_boxes.py && python3 graph757.py)
(cd Research/work-referee && python3 verify.py && python3 verify757.py)
(cd Research/work-golomb && python3 golomb707.py &&
  c++ -std=c++17 -O3 -Wall -Wextra -pedantic crosscheck.cpp -o "$tmpdir/check707" && "$tmpdir/check707")
c++ -std=c++17 -O3 -Wall -Wextra -pedantic Research/Theta/theta.cpp -o "$tmpdir/theta"
"$tmpdir/theta"
c++ -std=c++17 -O3 -Wall -Wextra -pedantic Research/Knuth/exact.cpp -o "$tmpdir/stable"
"$tmpdir/stable"
c++ -std=c++17 -O3 -Wall -Wextra -pedantic Research/work-wall/small.cpp -o "$tmpdir/small"
"$tmpdir/small"
(cd batches/001 && python3 ulam.py && python3 plane.py && python3 ladder.py)
(cd batches/002 && python3 green13.py && python3 board.py && python3 waerden.py)
python3 batches/003/verify.py > "$tmpdir/words"
cmp checks/words003.log "$tmpdir/words"
cat "$tmpdir/words"
python3 batches/003/verify.py --seeds > "$tmpdir/seeds"
c++ -std=c++17 -O3 -Wall -Wextra -pedantic batches/003/repair.cpp -o "$tmpdir/repair"
"$tmpdir/repair" 6 4 < "$tmpdir/seeds" > "$tmpdir/repair64"
cmp checks/repair64.log "$tmpdir/repair64"
cat "$tmpdir/repair64"
if [ "${FULL_REPAIR:-0}" = 1 ]; then
  "$tmpdir/repair" 8 6 < "$tmpdir/seeds" > "$tmpdir/repair86"
  cmp checks/repair86.log "$tmpdir/repair86"
  cat "$tmpdir/repair86"
fi
if [ "${FULL_DENSITY:-0}" = 1 ]; then
  c++ -std=c++17 -O3 -Wall -Wextra -pedantic batches/002/threshold.cpp -o "$tmpdir/threshold"
  "$tmpdir/threshold" > "$tmpdir/threshold.log"
  cmp checks/threshold.log "$tmpdir/threshold.log"
  tail -n 2 "$tmpdir/threshold.log"
fi
python3 batches/004/waerden28.py
python3 batches/004/zhao.py
python3 batches/004/ternary.py
c++ -std=c++17 -O3 -Wall -Wextra -pedantic batches/004/slices.cpp -o "$tmpdir/slices"
"$tmpdir/slices"
(cd batches/005 && python3 corners.py && python3 rado.py && python3 dyadic.py && python3 states.py && python3 sumshift.py)
(cd batches/006 && python3 compress.py && python3 area.py && python3 threshold.py && python3 roth.py && python3 cubes.py)
sh batches/007/replay.sh
sh batches/008/replay.sh
sh batches/009/replay.sh
sh batches/010/replay.sh
sh batches/011/replay.sh
sh batches/012/replay.sh
sh batches/013/replay.sh
sh batches/014/replay.sh
sh batches/015/replay.sh
sh batches/016/replay.sh
sh batches/017/replay.sh
sh batches/018/replay.sh
sh batches/019/replay.sh
sh batches/020/replay.sh
sh batches/021/replay.sh
sh batches/022/replay.sh
sh batches/023/replay.sh
sh batches/024/replay.sh
sh batches/025/replay.sh
sh batches/026/replay.sh
sh batches/027/replay.sh
sh batches/028/replay.sh
sh batches/029/replay.sh
sh batches/030/replay.sh
sh batches/031/replay.sh
sh batches/032/replay.sh
sh batches/033/replay.sh
sh batches/034/replay.sh
sh batches/035/replay.sh
sh batches/036/replay.sh
sh batches/037/replay.sh
sh batches/038/replay.sh
sh batches/039/replay.sh
sh batches/040/replay.sh
sh batches/041/replay.sh
sh batches/042/replay.sh
sh batches/043/replay.sh
sh batches/044/replay.sh
sh batches/045/replay.sh
sh batches/046/replay.sh
sh batches/047/replay.sh
sh batches/048/replay.sh
sh batches/049/replay.sh
sh batches/050/replay.sh
sh batches/051/replay.sh
sh batches/052/replay.sh
sh batches/053/replay.sh
sh batches/054/replay.sh
sh batches/055/replay.sh
sh batches/056/replay.sh
sh batches/057/replay.sh
sh batches/058/replay.sh
sh batches/059/replay.sh
sh batches/060/replay.sh
sh batches/061/replay.sh
sh batches/062/replay.sh
sh batches/063/replay.sh
sh batches/064/replay.sh
sh batches/065/replay.sh
sh batches/066/replay.sh
sh batches/067/replay.sh
sh batches/068/replay.sh
sh batches/069/replay.sh
sh batches/070/replay.sh
echo "Requested finite replays completed."
