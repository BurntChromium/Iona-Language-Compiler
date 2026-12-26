"""Two bodies on a torus pull on each other for a number of steps, updated in place."""

from dataclasses import dataclass

SIZE = 1_000_000
STEPS = 300_000


@dataclass
class Body:
    x: int
    y: int
    vx: int
    vy: int


a = Body(x=10, y=20, vx=1, vy=0)
b = Body(x=999_000, y=500, vx=0, vy=2)

for _ in range(STEPS):
    ax = (b.x - a.x + SIZE) % 16
    ay = (b.y - a.y + SIZE) % 16
    bx = (a.x - b.x + SIZE) % 16
    by = (a.y - b.y + SIZE) % 16
    for body, pull_x, pull_y in ((a, ax, ay), (b, bx, by)):
        body.x = (body.x + body.vx) % SIZE
        body.y = (body.y + body.vy) % SIZE
        body.vx = (body.vx + pull_x) % 16
        body.vy = (body.vy + pull_y) % 16

print(a.x + a.y * 3 + b.x * 5 + b.y * 7 + a.vx * 11 + a.vy + b.vx * 13 + b.vy)
