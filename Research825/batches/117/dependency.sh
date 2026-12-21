set -eu
curl -fsSL --retry 3 https://raw.githubusercontent.com/Kuberwastaken/pitower/03856a37b4fe7c3a4d21386b8a7139925884c83a/PiTower.lean -o PiTower.lean
echo "3334a09c769ae12346f6e2684a640bd50099e67fc32f69a51125d4768dc9f9cc  PiTower.lean" | sha256sum -c -
lake env lean -o PiTower.olean PiTower.lean
