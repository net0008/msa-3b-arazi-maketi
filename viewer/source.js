// The files a map is read from: those the address names, or a file dropped onto the page,
// fetched, opened and checked by their headers. Their rows are read by the steps of
// prepare.js. A GLB is only told from a city file here, and opened by glb.js.
import { openCityInParts } from './footer.js'
import { free } from './free.js'
import { Told, say } from './language.js'
import { openTerrain, terrainTileMismatch } from './terrain.js'
import { OWN_TERRAIN, terrainMismatch, terrainStepOf } from './params.js'
import { discoverTiles } from './folders.js'
import { SetError, borderLines, chooseTiles, fileOrigin, gridTiles, loadedWhole, readSet, sceneOrigin, setArea, setCredit, terrainCredit, tileError, tileFolder, tileProblem, tileRange } from './tiles.js'

/** The bytes of a link. */
export const fetchBuffer = async link => (await answerTo(link)).arrayBuffer()

const loadError = (file, status) => new Told(status ? say('load.status', { file, status }) : say('load.refused', { file }))

async function answerTo (link) {
  let response
  try {
    // asked for already by index.html, once
    const early = globalThis.early?.[link]
    if (early) delete globalThis.early[link]
    response = await (early || fetch(link, /\.glb$/i.test(link) ? { headers: { Range: `bytes=0-${2 ** 20 - 1}` } } : {}))
  } catch {
    throw loadError(link)
  }
  if (!response.ok && response.status === 404 && !/\.glb$/i.test(link)) {
    try {
      const fresh = await fetch(link, { cache: 'reload' })
      if (fresh.ok) response = fresh
    } catch {}
  }
  if (!response.ok) throw loadError(link, response.status)
  return response
}

// what the reader finds wrong is the reason, in its own words, why the file is told to be damaged
const opened = (link, buffer, open) => {
  try {
    return { buffer, ...open(buffer) }
  } catch (error) {
    throw link ? Object.assign(new Error(`${link}: ${error.message}`), { damaged: true }) : error
  }
}

/** By what a file read again is known to be the same: its length and two mixes of all it holds. */
export function markOf (buffer) {
  const words = new Int32Array(buffer, 0, buffer.byteLength >>> 2)
  // whole numbers of 32 bits, and no function in the loop: anything else is an object for every word
  let a = 0x9e3779b9 | 0
  let b = buffer.byteLength | 0
  const mix = list => {
    let [x, y] = [a, b]
    for (let k = 0; k < list.length; k++) {
      x = Math.imul(x ^ list[k], 0x85ebca6b)
      x ^= x >>> 15
      y = Math.imul(y + list[k] | 0, 0xc2b2ae35)
      y ^= y >>> 13
    }
    a = x
    b = y
  }
  mix(words)
  mix(new Uint8Array(buffer, 4 * words.length))
  return `${buffer.byteLength} ${a >>> 0} ${b >>> 0}`
}

/** A file is not what it was when the map was opened. `dropped`: it has no address to open it by again. */
export class ChangedError extends Told {
  constructor (name, dropped) {
    super(say(dropped ? 'file.changed_dropped' : 'file.changed', { file: name }))
    this.dropped = dropped
  }
}

// what a thread tells when the terrain does not fit the roads; it puts in which place (prepare.js)
const anchorProblem = file => `${say('file.old_terrain', { file })} (%s)`

/** One city file, with the terrain file under it when the address asks for one. */
class FileSource {
  /** `from`: where its bytes can be read again, an address or the File that was dropped; `ground`: the terrain
   * file that came with it, dropped too or in the same GLB. */
  constructor (name, buffer, from = null, ground = null) {
    this.name = name
    this.from = from
    this.terrainFile = ground
    this.city = opened(null, buffer, openCityInParts)
    const { header } = this.city
    Object.assign(this, { header, unit: header.unit_m, system: header.system, areaKey: header.area && header.area.key, set: null, whole: true })
  }

  /** Lets go of the bytes of its files, some megabytes, once all that is drawn is worked out: whether there
   * were any. They must be read by nobody any more. */
  letGo () {
    if (!this.from || !this.city.buffer || this.filling) return false
    for (const file of [this.city, this.held?.terrain]) {
      if (!file) continue
      file.mark ??= markOf(file.buffer)
      free(file.buffer)
      file.buffer = null
    }
    this.bytes = null
    return true
  }

  /** Has the bytes there again, for what is asked for only now: read where they came from, and refused when
   * they are not the same. */
  async refill () {
    if (this.city.buffer) return
    await (this.filling ??= this.#fill().finally(() => { this.filling = null }))
  }

  async #fill () {
    const { from, city, held } = this
    const dropped = typeof from !== 'string'
    // a browser refuses to read a dropped file that was written since
    const read = dropped ? from.arrayBuffer().catch(() => { throw new ChangedError(this.name, true) }) : fetchBuffer(from)
    const [cityBytes, terrainBytes] = await Promise.all([read, held && this.#groundBytes(held.link)])
    if (markOf(cityBytes) !== city.mark) throw new ChangedError(this.name, dropped)
    if (held && markOf(terrainBytes) !== held.terrain.mark) throw new ChangedError(held.link === OWN_TERRAIN ? this.terrainFile.name : held.link, dropped)
    city.buffer = cityBytes
    if (held) held.terrain.buffer = terrainBytes
  }

  // of the terrain file an address names, or of the one that was dropped
  #groundBytes (link) {
    if (link !== OWN_TERRAIN) return fetchBuffer(link)
    if (!this.terrainFile) return Promise.reject(new Told(say('file.no_terrain', { file: this.name })))
    return this.terrainFile.arrayBuffer().catch(() => { throw new ChangedError(this.terrainFile.name, true) })
  }

  /** Whether a terrain lies beside the city file, or is asked for. */
  async hasTerrain (params) {
    if (params.terrain || this.terrainFile) return true
    if (!params.file || !/\.city\.parquet$/.test(params.file)) return false
    return fetch(params.file.replace(/\.city\.parquet$/, '.terrain.parquet'), { method: 'HEAD' }).then(answer => answer.ok, () => false)
  }

  /** What is drawn of it: { files, origin, extent, borders, credit, ... }. */
  async choose (target, params) {
    const { header, unit } = this
    const origin = fileOrigin(header)
    const edge = tile => Math.round(tile.size_m / unit)
    const file = { label: null, city: this.city, terrain: params.terrain ? await this.#terrain(params) : null }
    return {
      files: [file],
      terrainStep: file.terrain && terrainStepOf(params, file.terrain.header.cell_m),
      header,
      origin,
      extent: header.extent_m,
      borders: header.tile_grid ? borderLines(gridTiles(header), edge(header.tile_grid), origin) : header.tile ? borderLines([header.tile], edge(header.tile), origin) : [],
      credit: header.attribution,
      terrain: file.terrain && { file: params.terrain, sources: file.terrain.header.sources.map(s => s.key) },
      chosen: null
    }
  }

  // the terrain file named by ?terrain=, checked against the city file it is to lie under:
  // its system and extent; the anchors are compared when the roads are read (prepare.js)
  async #terrain ({ terrain: link }) {
    if (this.held?.link !== link) {
      const buffer = await (this.early?.link === link ? this.early.buffer : this.#groundBytes(link))
      this.held = { link, terrain: opened(null, buffer, openTerrain) }
      this.early = null
    }
    const { terrain } = this.held
    const name = link === OWN_TERRAIN ? this.terrainFile.name : link
    const field = terrainMismatch(this.header, terrain.header)
    if (field) throw new Told(say('file.other_terrain', { file: name, field }))
    return { ...terrain, label: null, anchorProblem: anchorProblem(name) }
  }
}

/** A tile set, drawn whole or as the window of tiles around the camera's target. */
class SetSource {
  constructor (set, params) {
    Object.assign(this, { set, name: set.link, unit: set.unitM, areaKey: setArea(set, set.link, params.view), whole: loadedWhole(set.tiles, set.sizeM, params.window) })
    this.cities = new Map()
    this.terrains = new Map()
  }

  get system () { return this.set.system }

  async hasTerrain () { return this.set.hasTerrain }

  // the chosen tiles, each fetched, opened and checked by its own header against its file
  // name, its folder and the set (`tile`, `unit_m`, and `system`: a point set's from its
  // set.json, a strip's that of its first tile read). Tiles held already are reused.
  tiles (chosen) {
    const { set } = this
    return Promise.all(chosen.map(async entry => {
      const key = `${entry.i},${entry.j}`
      if (!this.cities.has(key)) {
        const link = set.folder + entry.file
        const city = opened(link, await fetchBuffer(link), openCityInParts)
        const field = tileProblem(city.header, entry, set)
        if (field) throw tileError(link, set.link, field)
        this.cities.set(key, { label: link, city, i: entry.i, j: entry.j })
      }
      return this.cities.get(key)
    }))
  }

  // the terrain tile beside each (`<i>_<j>.terrain.parquet` in the same folder), checked
  // against its city tile (`system` and the five `tile` fields)
  async #terrain (chosen, cities) {
    const { set } = this
    if (!set.hasTerrain) throw new SetError(say('set.no_terrain', { file: set.link }))
    return Promise.all(chosen.map(async (entry, n) => {
      const key = `${entry.i},${entry.j}`
      if (!this.terrains.has(key)) {
        const link = set.folder + entry.terrainFile
        const terrain = opened(link, await fetchBuffer(link), openTerrain)
        const field = terrainTileMismatch(terrain.header, cities[n].city.header)
        if (field) throw new SetError(say('file.other_terrain', { file: link, field }))
        this.terrains.set(key, { ...terrain, label: link, anchorProblem: anchorProblem(link) })
      }
      return this.terrains.get(key)
    }))
  }

  /** The rectangle of tiles, in metres from the system's origin. */
  extentOf (tiles) {
    const [a0, a1, b0, b1] = tileRange(tiles)
    const { sizeM } = this.set
    return [a0 * sizeM, b0 * sizeM, (a1 + 1) * sizeM, (b1 + 1) * sizeM]
  }

  async choose (target, params) {
    const { set } = this
    const [i0, i1, j0, j1] = tileRange(set.tiles)
    const chosen = chooseTiles(set.tiles, set.sizeM, params.window, target || [(i0 + i1 + 1) / 2 * set.sizeM, (j0 + j1 + 1) / 2 * set.sizeM])
    if (!chosen.length) return null
    const cities = await this.tiles(chosen)
    const terrains = params.terrain ? await this.#terrain(chosen, cities) : null
    const steps = terrains?.map(t => terrainStepOf(params, t.header.cell_m, set.sizeM))
    // only the tiles drawn are held
    const drawn = new Set(chosen.map(t => `${t.i},${t.j}`))
    for (const held of [this.cities, this.terrains]) for (const key of [...held.keys()]) if (!drawn.has(key)) held.delete(key)
    const origin = sceneOrigin(chosen, set.edge)
    return {
      terrainStep: steps && steps[0],
      files: cities.map((file, n) => ({ ...file, terrain: terrains && terrains[n] })),
      header: cities[0].city.header,
      origin,
      extent: this.extentOf(chosen),
      borders: borderLines(chosen, set.edge, origin),
      credit: setCredit(cities.map(c => c.city.header.attribution)),
      // the source keys the terrain tiles list, and their credits, each once
      terrain: terrains && {
        file: set.link,
        tiles: terrains.length,
        sources: [...new Set(terrains.flatMap(t => t.header.sources.map(s => s.key)))],
        credit: terrainCredit(terrains.map(t => t.header.attribution))
      },
      chosen
    }
  }
}

/** A set opened by the link of its set.json: read and checked, the tiles of its folder named
 * by the index or listing, the first of them read for the system of a strip (a point set's
 * system is its set.json's). */
async function openSet (link, buffer, params) {
  let json
  try {
    json = JSON.parse(new TextDecoder().decode(buffer))
  } catch {
    throw new SetError(say('settings.not_json', { file: link }))
  }
  const set = { ...readSet(json, link, params.strip), link }
  set.folder = tileFolder(link, set)
  set.tiles = await discoverTiles(set.folder, fetch)
  const source = new SetSource(set, params)
  if (!set.system) set.system = (await source.tiles([set.tiles[0]]))[0].city.header.system
  return source
}

const GLB = 0x46546C67 // the first four bytes of one
const HEAD = 20 // bytes: the file's head and that of its JSON

/** What a stream of bytes gives, as far as it is asked for. `more(from, to)`: the stream of a part further on, where
 * this one is the beginning of `length` bytes only. */
class Coming {
  constructor (stream, more = null, length = Infinity) { Object.assign(this, { reader: stream.getReader(), more, length, got: new Uint8Array(0), ended: false }) }

  /** At least the first `n` bytes, or all there are. */
  async first (n) {
    const parts = [this.got]
    let length = this.got.length
    while (length < n && !this.ended) {
      const { done, value } = await this.reader.read()
      if (done) {
        if (this.more && length < this.length) this.reader = (await this.more(length, Math.min(n, this.length))).getReader()
        else this.ended = true
      } else {
        parts.push(value)
        length += value.length
      }
    }
    if (parts.length > 1) {
      this.got = new Uint8Array(length)
      let at = 0
      for (const part of parts) {
        this.got.set(part, at)
        at += part.length
      }
    }
    return this.got
  }

  /** No more of it is wanted. */
  leave () { this.reader.cancel().catch(() => {}) }
}

/**
 * A file read from `stream`: { bytes }, all of it, or of a GLB of the project's export { city, terrain }, the files it was
 * made from, which lie in it before all shapes (`source` of its `asset.extras.terrabake`): no more of it is read then.
 * `shapes`: the GLB itself is wanted. `more`, `length`: see `Coming`.
 */
export async function readWithin (stream, shapes = false, more = null, length = Infinity) {
  const coming = new Coming(stream, more, length)
  const all = async () => ({ bytes: (await coming.first(Infinity)).buffer })
  const head = await coming.first(HEAD)
  const number = at => new DataView(coming.got.buffer).getUint32(at, true)
  if (shapes || head.length < HEAD || number(0) !== GLB) return all()
  const shapesAt = HEAD + number(12) + 8 // behind its JSON and the head of its numbers
  const start = await coming.first(shapesAt)
  if (start.length < shapesAt) return all()
  let json
  try { json = JSON.parse(new TextDecoder().decode(start.subarray(HEAD, shapesAt - 8))) } catch { return all() }
  const within = json.asset?.extras?.terrabake?.source
  const place = n => {
    const view = json.bufferViews?.[n]
    return view && !view.buffer ? [shapesAt + (view.byteOffset ?? 0), shapesAt + (view.byteOffset ?? 0) + view.byteLength] : null
  }
  const [city, terrain] = [within?.city, within?.terrain].map(place)
  if (!city) return all()
  const end = Math.max(city[1], terrain?.[1] ?? 0)
  const found = await coming.first(end)
  if (found.length < end) return all()
  coming.leave()
  const cut = ([from, to]) => found.slice(from, to).buffer
  return { city: cut(city), terrain: terrain && cut(terrain) }
}

// The same of a link. index.html asks for the first bytes alone; a server that gives no parts sends all, and what is not
// wanted of it is left.
async function readGlb (link, shapes) {
  const answer = await answerTo(link)
  if (answer.status !== 206) return readWithin(answer.body, shapes)
  const length = Number(/\/(\d+)$/.exec(answer.headers.get('Content-Range') ?? '')?.[1])
  if (!length) return readWithin((await fetch(link)).body, shapes)
  const more = async (from, to) => {
    const next = await fetch(link, { headers: { Range: `bytes=${from}-${to - 1}` } })
    if (next.status !== 206) throw loadError(link, next.status)
    return next.body
  }
  return readWithin(answer.body, shapes, more, length)
}

/** Whether a file is a GLB, by its first four bytes. */
export const isGlb = buffer => buffer.byteLength >= 4 && new DataView(buffer).getUint32(0, true) === GLB

/** The map the address names (`params.file`), or a dropped file { name, buffer, file, terrain }; a GLB as
 * { glb: true, name, bytes }. */
export async function openSource (params, dropped = null) {
  // of a GLB the files it was made from, held as if they had been dropped
  const packed = (name, { city, terrain }) => Object.assign(new FileSource(name, city, new File([city], name), terrain && new File([terrain], name)), { bytes: city })
  if (dropped && isGlb(dropped.buffer)) return { glb: true, name: dropped.name, bytes: dropped.buffer }
  if (dropped) return Object.assign(new FileSource(dropped.name, dropped.buffer, dropped.file, dropped.terrain), { bytes: dropped.buffer })
  // a terrain file is on its way beside the city file
  const early = params.terrain && params.terrain !== OWN_TERRAIN && !params.set ? { link: params.terrain, buffer: fetchBuffer(params.terrain) } : null
  early?.buffer.catch(() => {}) // told where it is waited for
  let buffer
  if (/\.glb$/i.test(params.file)) {
    const found = await readGlb(params.file, params.shapes)
    if (found.city) return packed(params.file, found)
    buffer = found.bytes
  } else buffer = await fetchBuffer(params.file)
  if (isGlb(buffer)) return { glb: true, name: params.file, bytes: buffer }
  const source = params.set ? await openSet(params.file, buffer, params) : new FileSource(params.file, buffer, params.file)
  return Object.assign(source, { bytes: buffer, early })
}
